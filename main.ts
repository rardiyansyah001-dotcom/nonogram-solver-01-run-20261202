// Nonogram solver: exact line propagation, full probing (both trials, with
// agreement intersection) and backtracking on the most informative cell.
// Deterministic by construction: no clock, no randomness, every budget is
// counted in line analyses, so two runs write the same bytes. Propagation is
// incremental: only dirty lines are re-analysed, which makes probing cheap.
// One run answers every instance under /input/<id>/ with
// /output/<id>/solution.txt ('#' filled, '.' empty, one line a row).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// Cell states.
const U = 0; // unknown
const F = 1; // filled
const E = 2; // empty

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    w,
    h,
    rows: lines.slice(1, 1 + h).map(clue),
    cols: lines.slice(1 + h, 1 + h + w).map(clue),
  };
}

// ---------------------------------------------------------------------------
// Line solving: for one line (cells + block lengths) find every cell forced
// in all placements consistent with the known cells. Two boolean dynamic
// programs: pre[b][i] = first b blocks fit in cells [0, i) with every filled
// cell there covered; suf[b][i] = blocks b.. fit in cells [i, n) with every
// filled cell there covered. A cell can be filled iff some block covers it in
// a placement witnessed by pre/suf; it can be empty iff the blocks split
// around it. Returns 1 when the line forced at least one cell, 0 when
// nothing changed, -1 on contradiction. `forced` holds the forced values.
// ---------------------------------------------------------------------------
const MAXN = 80;
const MAXK = 80;
const pre = new Uint8Array((MAXK + 1) * (MAXN + 1));
const suf = new Uint8Array((MAXK + 1) * (MAXN + 1));
const emptyPref = new Int32Array(MAXN + 1);
const diff = new Int32Array(MAXN + 1);
const canFill = new Uint8Array(MAXN);
const canEmpty = new Uint8Array(MAXN);

function solveLine(
  cells: Uint8Array,
  blocks: number[],
  forced: Int8Array,
): number {
  const n = cells.length;
  const k = blocks.length;
  const W = n + 1;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === E ? 1 : 0);
  const blockOk = (a: number, b: number): boolean =>
    emptyPref[b] - emptyPref[a] === 0; // cells [a, b) hold no known-empty cell

  pre[0] = 1;
  for (let i = 1; i <= n; i++) pre[i] = pre[i - 1] && cells[i - 1] !== F ? 1 : 0;
  for (let b = 1; b <= k; b++) {
    const len = blocks[b - 1];
    const row = b * W;
    const prev = (b - 1) * W;
    pre[row] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== F && pre[row + i - 1]) v = 1;
      else {
        // Block b-1 occupies [t, i): the blocks before it must fit in
        // [0, t-1), leaving cell t-1 as the separator (never part of a
        // block, so a prefix whose last block ends at t-1 cannot precede it).
        const t = i - len;
        if (t >= 0 && blockOk(t, i)) {
          if (t === 0) {
            if (b === 1) v = 1;
          } else if (cells[t - 1] !== F && pre[prev + t - 1]) v = 1;
        }
      }
      pre[row + i] = v;
    }
  }
  if (!pre[k * W + n]) return -1; // no placement at all

  const kRow = k * W;
  suf[kRow + n] = 1;
  for (let i = n - 1; i >= 0; i--)
    suf[kRow + i] = suf[kRow + i + 1] && cells[i] !== F ? 1 : 0;
  for (let b = k - 1; b >= 0; b--) {
    const len = blocks[b];
    const row = b * W;
    const next = (b + 1) * W;
    suf[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== F && suf[row + i + 1]) v = 1;
      else {
        const e = i + len;
        if (
          e <= n &&
          blockOk(i, e) &&
          (e === n || cells[e] !== F) &&
          suf[next + (e === n ? n : e + 1)]
        )
          v = 1;
      }
      suf[row + i] = v;
    }
  }

  diff.fill(0, 0, n + 1);
  for (let b = 0; b < k; b++) {
    const len = blocks[b];
    const prow = b * W;
    const srow = (b + 1) * W;
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      // The blocks before b must fit in [0, s-1), cell s-1 the separator.
      const left = s === 0 ? (b === 0 ? 1 : 0) : pre[prow + s - 1];
      if (
        left &&
        (s === 0 || cells[s - 1] !== F) &&
        blockOk(s, e) &&
        (e === n || cells[e] !== F) &&
        suf[srow + (e === n ? n : e + 1)]
      ) {
        diff[s]++;
        diff[e]--;
      }
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    canFill[i] = run > 0 ? 1 : 0;
  }
  for (let i = 0; i < n; i++) {
    let v = 0;
    if (cells[i] !== F) {
      for (let b = 0; b <= k; b++) {
        if (pre[b * W + i] && suf[b * W + i + 1]) {
          v = 1;
          break;
        }
      }
    }
    canEmpty[i] = v;
  }

  let changed = 0;
  for (let i = 0; i < n; i++) {
    forced[i] = 0;
    if (!canFill[i] && !canEmpty[i]) return -1;
    if (cells[i] === U) {
      if (canFill[i] && !canEmpty[i]) {
        forced[i] = F;
        changed = 1;
      } else if (canEmpty[i] && !canFill[i]) {
        forced[i] = E;
        changed = 1;
      }
    }
  }
  return changed;
}

// ---------------------------------------------------------------------------
// Counting line analysis (branching only): how many completions a line has
// and, per cell, in how many of them it is filled. Counts are capped so they
// stay exact in a double. Same recurrences as solveLine, with addition.
// ---------------------------------------------------------------------------
const CAP = 1e12;
const cntPre = new Float64Array((MAXK + 1) * (MAXN + 1));
const cntSuf = new Float64Array((MAXK + 1) * (MAXN + 1));
const fillCount = new Float64Array(MAXN);

function countLine(
  cells: Uint8Array,
  blocks: number[],
): { total: number; fill: Float64Array } {
  const n = cells.length;
  const k = blocks.length;
  const W = n + 1;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === E ? 1 : 0);
  const blockOk = (a: number, b: number): boolean => emptyPref[b] - emptyPref[a] === 0;

  cntPre[0] = 1;
  for (let i = 1; i <= n; i++)
    cntPre[i] = cells[i - 1] !== F ? cntPre[i - 1] : 0;
  for (let b = 1; b <= k; b++) {
    const len = blocks[b - 1];
    const row = b * W;
    const prev = (b - 1) * W;
    cntPre[row] = 0;
    for (let i = 1; i <= n; i++) {
      let v = cells[i - 1] !== F ? cntPre[row + i - 1] : 0;
      const t = i - len;
      if (t >= 0 && blockOk(t, i)) {
        if (t === 0) {
          if (b === 1) v += 1;
        } else if (cells[t - 1] !== F) v += cntPre[prev + t - 1];
      }
      cntPre[row + i] = v > CAP ? CAP : v;
    }
  }
  const total = cntPre[k * W + n];
  if (total === 0) return { total: 0, fill: fillCount };

  const kRow = k * W;
  cntSuf[kRow + n] = 1;
  for (let i = n - 1; i >= 0; i--)
    cntSuf[kRow + i] = cells[i] !== F ? cntSuf[kRow + i + 1] : 0;
  for (let b = k - 1; b >= 0; b--) {
    const len = blocks[b];
    const row = b * W;
    const next = (b + 1) * W;
    cntSuf[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = cells[i] !== F ? cntSuf[row + i + 1] : 0;
      const e = i + len;
      if (
        e <= n &&
        blockOk(i, e) &&
        (e === n || cells[e] !== F)
      )
        v += cntSuf[next + (e === n ? n : e + 1)];
      cntSuf[row + i] = v > CAP ? CAP : v;
    }
  }

  fillCount.fill(0, 0, n);
  for (let b = 0; b < k; b++) {
    const len = blocks[b];
    const prow = b * W;
    const srow = (b + 1) * W;
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      if (
        !blockOk(s, e) ||
        (s > 0 && cells[s - 1] === F) ||
        (e < n && cells[e] === F)
      )
        continue;
      const left = s === 0 ? (b === 0 ? 1 : 0) : cntPre[prow + s - 1];
      if (!left) continue;
      const right = cntSuf[srow + (e === n ? n : e + 1)];
      if (!right) continue;
      const ways = left * right > CAP ? CAP : left * right;
      for (let c = s; c < e; c++) {
        fillCount[c] += ways;
        if (fillCount[c] > CAP) fillCount[c] = CAP;
      }
    }
  }
  return { total, fill: fillCount };
}

// ---------------------------------------------------------------------------
// Loopy belief propagation (the top-1 scheme): factor graph with cells as
// variables and row/column clues as factors. Per line, a log-space weighted
// DP (logFwd/logBwd) gives the factor-to-cell messages in O(n*k) via a
// linear-space shift and a difference array over placements. Damping 0.5,
// 4 sweeps per decimation round, fix the confident cells (belief > 0.995)
// in batches of 100, else the single most confident cell. Deterministic:
// no clock, no randomness.
// ---------------------------------------------------------------------------
const LOG0 = -1e9;
const bpLogFwd = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpLogBwd = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpFwdLin = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpBwdLin = new Float64Array((MAXK + 1) * (MAXN + 1));
const bpPrefLa = new Float64Array(MAXN + 1);
const bpDiffW = new Float64Array(MAXN + 1);
const bpW1 = new Float64Array(MAXN);
const bpW0 = new Float64Array(MAXN);
const bpLa = new Float64Array(MAXN);
const bpLb = new Float64Array(MAXN);
const bpMsg = new Float64Array(MAXN);
const bpExpLa = new Float64Array(MAXN);
const bpExpLb = new Float64Array(MAXN);

function bpLogAddExp(a: number, b: number): number {
  if (a < -1e8) return b;
  if (b < -1e8) return a;
  const m = a > b ? a : b;
  return m + Math.log1p(Math.exp(-Math.abs(a - b)));
}

// Factor-to-cell message probabilities (filled) for one line. la/lb are the
// log incoming messages per cell; out[i] is the message for cell i.
function bpLineMsg(
  n: number,
  blocks: number[],
  la: Float64Array,
  lb: Float64Array,
  out: Float64Array,
): void {
  const k = blocks.length;
  const W = n + 1;
  for (let i = 0; i < n; i++) {
    bpPrefLa[i + 1] = bpPrefLa[i] + la[i];
    bpExpLa[i] = Math.exp(la[i]);
    bpExpLb[i] = Math.exp(lb[i]);
  }
  const sumLa = (a: number, b: number): number => bpPrefLa[b] - bpPrefLa[a];
  bpLogFwd.fill(LOG0, 0, (k + 1) * W);
  bpLogBwd.fill(LOG0, 0, (k + 1) * W);
  bpLogFwd[0] = 0;
  for (let i = 1; i <= n; i++) bpLogFwd[i] = bpLogFwd[i - 1] + lb[i - 1];
  for (let b = 1; b <= k; b++) {
    const len = blocks[b - 1];
    const row = b * W;
    const prev = (b - 1) * W;
    for (let i = 1; i <= n; i++) {
      let v = bpLogFwd[row + i - 1] + lb[i - 1];
      const t = i - len;
      if (t >= 0) {
        let term = LOG0;
        if (t === 0) {
          if (b === 1) term = sumLa(0, i);
        } else term = bpLogFwd[prev + t - 1] + lb[t - 1] + sumLa(t, i);
        v = bpLogAddExp(v, term);
      }
      bpLogFwd[row + i] = v;
    }
  }
  const kRow = k * W;
  bpLogBwd[kRow + n] = 0;
  for (let i = n - 1; i >= 0; i--) bpLogBwd[kRow + i] = bpLogBwd[kRow + i + 1] + lb[i];
  for (let b = k - 1; b >= 0; b--) {
    const len = blocks[b];
    const row = b * W;
    const next = (b + 1) * W;
    for (let i = n - 1; i >= 0; i--) {
      let v = bpLogBwd[row + i + 1] + lb[i];
      const e = i + len;
      if (e <= n) {
        const term =
          sumLa(i, e) + (e === n ? bpLogBwd[next + n] : lb[e] + bpLogBwd[next + e + 1]);
        v = bpLogAddExp(v, term);
      }
      bpLogBwd[row + i] = v;
    }
  }
  let sF = -Infinity;
  let sB = -Infinity;
  for (let i = 0; i < (k + 1) * W; i++) {
    if (bpLogFwd[i] > sF) sF = bpLogFwd[i];
    if (bpLogBwd[i] > sB) sB = bpLogBwd[i];
  }
  if (sF < -1e8 || sB < -1e8) {
    out.fill(0.5, 0, n);
    return;
  }
  for (let i = 0; i < (k + 1) * W; i++) {
    bpFwdLin[i] = Math.exp(bpLogFwd[i] - sF);
    bpBwdLin[i] = Math.exp(bpLogBwd[i] - sB);
  }
  bpDiffW.fill(0, 0, n + 1);
  for (let b = 0; b < k; b++) {
    const len = blocks[b];
    const prow = b * W;
    const srow = (b + 1) * W;
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      const left = s === 0 ? (b === 0 ? 1 : 0) : bpFwdLin[prow + s - 1] * bpExpLb[s - 1];
      if (!left) continue;
      const right = e === n ? bpBwdLin[srow + n] : bpExpLb[e] * bpBwdLin[srow + e + 1];
      if (!right) continue;
      const wgt = left * Math.exp(sumLa(s, e)) * right;
      if (wgt > 0) {
        bpDiffW[s] += wgt;
        bpDiffW[e] -= wgt;
      }
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += bpDiffW[i];
    bpW1[i] = run;
  }
  for (let i = 0; i < n; i++) {
    let s0 = 0;
    for (let b = 0; b <= k; b++) s0 += bpFwdLin[b * W + i] * bpBwdLin[b * W + i + 1];
    bpW0[i] = bpExpLb[i] * s0;
  }
  for (let i = 0; i < n; i++) {
    const a = bpExpLa[i];
    const b = bpExpLb[i];
    const m1 = a > 0 ? bpW1[i] / a : 0;
    const m0 = b > 0 ? bpW0[i] / b : 0;
    out[i] = m1 + m0 === 0 ? 0.5 : m1 / (m1 + m0);
  }
}

// Verify a fully fixed grid against every clue. Returns the number of
// violated lines (0 = valid solution).
function clueOf(cells: Uint8Array, n: number): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === F) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}
function sameClue(a: number[], b: number[]): boolean {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}
function countViolations(p: Puzzle, grid: Uint8Array): number {
  const { w, h, rows, cols } = p;
  const tmp = new Uint8Array(MAXN);
  let bad = 0;
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) tmp[x] = grid[y * w + x];
    if (!sameClue(clueOf(tmp, w), rows[y])) bad++;
  }
  for (let x = 0; x < w; x++) {
    for (let y = 0; y < h; y++) tmp[y] = grid[y * w + x];
    if (!sameClue(clueOf(tmp, h), cols[x])) bad++;
  }
  return bad;
}

class Solver {
  p: Puzzle;
  grid: Uint8Array;
  work = 0;
  budget: number;
  lineCells = new Uint8Array(MAXN);
  forced = new Int8Array(MAXN);
  queue: number[];
  inQueue: Uint8Array;
  dirtyRows = new Uint8Array(MAXN);
  dirtyCols = new Uint8Array(MAXN);

  constructor(p: Puzzle, budget: number) {
    this.p = p;
    this.grid = new Uint8Array(p.w * p.h);
    this.budget = budget;
    this.queue = [];
    this.inQueue = new Uint8Array(p.w + p.h);
  }

  enqueue(id: number): void {
    if (!this.inQueue[id]) {
      this.inQueue[id] = 1;
      this.queue.push(id);
    }
  }

  // Propagate to a fixed point over the dirty lines. Returns
  // 'solved' | 'stuck' | 'contra' | 'budget'.
  propagate(
    grid: Uint8Array,
    dirtyRows: Uint8Array,
    dirtyCols: Uint8Array,
  ): string {
    const { w, h, rows, cols } = this.p;
    this.queue.length = 0;
    this.inQueue.fill(0);
    for (let y = 0; y < h; y++) if (dirtyRows[y]) this.enqueue(y);
    for (let x = 0; x < w; x++) if (dirtyCols[x]) this.enqueue(h + x);
    let qi = 0;
    while (qi < this.queue.length) {
      if (this.work >= this.budget) return 'budget';
      const id = this.queue[qi++];
      this.inQueue[id] = 0;
      const isRow = id < h;
      const idx = isRow ? id : id - h;
      let cells: Uint8Array;
      if (isRow) {
        cells = grid.subarray(idx * w, (idx + 1) * w);
      } else {
        for (let y = 0; y < h; y++) this.lineCells[y] = grid[y * w + idx];
        cells = this.lineCells.subarray(0, h);
      }
      this.work++;
      const r = solveLine(cells, isRow ? rows[idx] : cols[idx], this.forced);
      if (r < 0) return 'contra';
      if (r === 0) continue;
      const n = cells.length;
      for (let i = 0; i < n; i++) {
        const v = this.forced[i];
        if (!v) continue;
        if (isRow) {
          const gi = idx * w + i;
          if (grid[gi] === U) {
            grid[gi] = v;
            this.enqueue(h + i);
          }
        } else {
          const gi = i * w + idx;
          if (grid[gi] === U) {
            grid[gi] = v;
            this.enqueue(i);
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
    return 'solved';
  }

  propagateAll(grid: Uint8Array): string {
    this.dirtyRows.fill(1, 0, this.p.h);
    this.dirtyCols.fill(1, 0, this.p.w);
    return this.propagate(grid, this.dirtyRows, this.dirtyCols);
  }

  // One trial: set a cell, propagate only its row and column to start.
  trial(
    grid: Uint8Array,
    cell: number,
    value: number,
  ): { status: string; grid: Uint8Array } {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.p.h);
    const dc = new Uint8Array(this.p.w);
    dr[(cell / this.p.w) | 0] = 1;
    dc[cell % this.p.w] = 1;
    const status = this.propagate(g, dr, dc);
    return { status, grid: g };
  }

  // Full probing: every unknown cell is tried both ways. A contradiction
  // forces the other value (adopting that trial's whole propagated grid,
  // which is sound under the forced value); cells both trials agree on are
  // set. Rounds repeat until one moves nothing. Returns 'solved' | 'stuck' |
  // 'contra' | 'budget'.
  probe(grid: Uint8Array): string {
    const { w, h } = this.p;
    for (let round = 0; round < 64; round++) {
      let moved = false;
      // Unknown cells, most constrained lines first.
      const order: number[] = [];
      const lineOrder: number[] = [];
      for (let y = 0; y < h; y++) {
        let u = 0;
        for (let x = 0; x < w; x++) if (grid[y * w + x] === U) u++;
        if (u > 0) lineOrder.push(y * 1000 + u);
      }
      lineOrder.sort((a, b) => (a % 1000) - (b % 1000));
      for (const key of lineOrder) {
        const y = (key / 1000) | 0;
        for (let x = 0; x < w; x++) {
          const at = y * w + x;
          if (grid[at] === U) order.push(at);
        }
      }
      for (const cell of order) {
        if (grid[cell] !== U) continue;
        if (this.work >= this.budget) return 'budget';
        const a = this.trial(grid, cell, F);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        if (a.status === 'budget') return 'budget';
        const b = this.trial(grid, cell, E);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (b.status === 'budget') return 'budget';
        if (a.status === 'contra' && b.status === 'contra') return 'contra';
        if (a.status === 'contra') {
          grid.set(b.grid);
          moved = true;
          continue;
        }
        if (b.status === 'contra') {
          grid.set(a.grid);
          moved = true;
          continue;
        }
        // Both trials stalled: keep what they agree on.
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) moved = true;
      }
      if (!moved) {
        const st = this.propagateAll(grid);
        return st === 'solved' ? 'solved' : st === 'contra' ? 'contra' : st === 'budget' ? 'budget' : 'stuck';
      }
      const st = this.propagateAll(grid);
      if (st === 'solved') return 'solved';
      if (st === 'contra') return 'contra';
      if (st === 'budget') return 'budget';
    }
    return 'stuck';
  }

  // Most informative unknown cell: from the line with fewest unknowns, the
  // cell whose filled fraction is closest to a half. Returns cell + value to
  // try first, or null when no unknown cell remains.
  branchCell(grid: Uint8Array): { cell: number; value: number } | null {
    const { w, h, rows, cols } = this.p;
    let bestY = -1;
    let bestU = Infinity;
    for (let y = 0; y < h; y++) {
      let u = 0;
      for (let x = 0; x < w; x++) if (grid[y * w + x] === U) u++;
      if (u > 0 && u < bestU) {
        bestU = u;
        bestY = y;
      }
    }
    let bestX = -1;
    let bestUc = Infinity;
    for (let x = 0; x < w; x++) {
      let u = 0;
      for (let y = 0; y < h; y++) if (grid[y * w + x] === U) u++;
      if (u > 0 && u < bestUc) {
        bestUc = u;
        bestX = x;
      }
    }
    let cell = -1;
    let value = F;
    if (bestY >= 0 && bestU <= bestUc) {
      for (let x = 0; x < w; x++) this.lineCells[x] = grid[bestY * w + x];
      const { total, fill } = countLine(this.lineCells.subarray(0, w), rows[bestY]);
      this.work += 3;
      if (total > 0) {
        let bestScore = Infinity;
        for (let x = 0; x < w; x++) {
          if (grid[bestY * w + x] !== U) continue;
          const frac = fill[x] / total;
          const score = Math.abs(frac - 0.5);
          if (score < bestScore) {
            bestScore = score;
            cell = bestY * w + x;
            value = frac >= 0.5 ? F : E;
          }
        }
      }
      if (cell < 0) {
        for (let x = 0; x < w; x++) {
          if (grid[bestY * w + x] === U) {
            cell = bestY * w + x;
            break;
          }
        }
      }
    } else if (bestX >= 0) {
      for (let y = 0; y < h; y++) this.lineCells[y] = grid[y * w + bestX];
      const { total, fill } = countLine(this.lineCells.subarray(0, h), cols[bestX]);
      this.work += 3;
      if (total > 0) {
        let bestScore = Infinity;
        for (let y = 0; y < h; y++) {
          if (grid[y * w + bestX] !== U) continue;
          const frac = fill[y] / total;
          const score = Math.abs(frac - 0.5);
          if (score < bestScore) {
            bestScore = score;
            cell = y * w + bestX;
            value = frac >= 0.5 ? F : E;
          }
        }
      }
      if (cell < 0) {
        for (let y = 0; y < h; y++) {
          if (grid[y * w + bestX] === U) {
            cell = y * w + bestX;
            break;
          }
        }
      }
    }
    return cell < 0 ? null : { cell, value };
  }

  // Depth-first search. Returns true when `grid` holds a full solution.
  dfs(grid: Uint8Array, depth: number): boolean {
    if (depth > 4000) return false;
    for (;;) {
      const r = this.propagateAll(grid);
      if (r === 'solved') return true;
      if (r === 'contra' || r === 'budget') return false;
      const pr = this.probe(grid);
      if (pr === 'solved') return true;
      if (pr === 'contra' || pr === 'budget') return false;
      const bc = this.branchCell(grid);
      if (!bc) return false;
      for (const v of [bc.value, bc.value === F ? E : F]) {
        const copy = grid.slice();
        copy[bc.cell] = v;
        if (this.dfs(copy, depth + 1)) {
          grid.set(copy);
          return true;
        }
        if (this.work >= this.budget) return false;
      }
      return false;
    }
  }

  // Loopy BP + decimation. Fills `grid` with the BP result (respecting
  // cells already fixed there). Returns 'solved' (all fixed), 'stuck'
  // (rounds out with cells left), or 'budget'.
  bpSolve(grid: Uint8Array): string {
    const { w, h, rows, cols } = this.p;
    const N = w * h;
    const rmsg = new Float64Array(N).fill(0.5);
    const cmsg = new Float64Array(N).fill(0.5);
    const sweeps = 4;
    const batch = 100;
    const damp = 0.5;
    const maxRounds = 400;
    for (let at = 0; at < N; at++) {
      if (grid[at] === F) {
        rmsg[at] = 0.999999;
        cmsg[at] = 0.999999;
      } else if (grid[at] === E) {
        rmsg[at] = 0.000001;
        cmsg[at] = 0.000001;
      }
    }
    for (let round = 0; round < maxRounds; round++) {
      if (this.work >= this.budget) return 'budget';
      for (let s = 0; s < sweeps; s++) {
        for (let y = 0; y < h; y++) {
          for (let x = 0; x < w; x++) {
            const at = y * w + x;
            if (grid[at] === F) {
              bpLa[x] = 0;
              bpLb[x] = LOG0;
            } else if (grid[at] === E) {
              bpLa[x] = LOG0;
              bpLb[x] = 0;
            } else {
              const c = Math.min(0.999999, Math.max(0.000001, cmsg[at]));
              bpLa[x] = Math.log(c);
              bpLb[x] = Math.log(1 - c);
            }
          }
          this.work++;
          bpLineMsg(w, rows[y], bpLa, bpLb, bpMsg);
          for (let x = 0; x < w; x++) {
            const at = y * w + x;
            if (grid[at]) continue;
            const pc = Math.min(0.999999, Math.max(0.000001, bpMsg[x]));
            rmsg[at] = damp * rmsg[at] + (1 - damp) * pc;
          }
        }
        for (let x = 0; x < w; x++) {
          for (let y = 0; y < h; y++) {
            const at = y * w + x;
            if (grid[at] === F) {
              bpLa[y] = 0;
              bpLb[y] = LOG0;
            } else if (grid[at] === E) {
              bpLa[y] = LOG0;
              bpLb[y] = 0;
            } else {
              const r = Math.min(0.999999, Math.max(0.000001, rmsg[at]));
              bpLa[y] = Math.log(r);
              bpLb[y] = Math.log(1 - r);
            }
          }
          this.work++;
          bpLineMsg(h, cols[x], bpLa, bpLb, bpMsg);
          for (let y = 0; y < h; y++) {
            const at = y * w + x;
            if (grid[at]) continue;
            const pc = Math.min(0.999999, Math.max(0.000001, bpMsg[y]));
            cmsg[at] = damp * cmsg[at] + (1 - damp) * pc;
          }
        }
      }
      let unfixed = 0;
      let bestAt = -1;
      let bestConf = -1;
      let bestVal = 0;
      let fixedThisRound = 0;
      for (let at = 0; at < N; at++) {
        if (grid[at]) continue;
        unfixed++;
        const r = rmsg[at];
        const c = cmsg[at];
        const num = r * c;
        const den = num + (1 - r) * (1 - c);
        const b = den === 0 ? 0.5 : num / den;
        const conf = Math.abs(b - 0.5);
        if (conf > bestConf) {
          bestConf = conf;
          bestAt = at;
          bestVal = b >= 0.5 ? F : E;
        }
        if (conf > 0.495 && fixedThisRound < batch) {
          grid[at] = b >= 0.5 ? F : E;
          fixedThisRound++;
        }
      }
      if (unfixed - fixedThisRound === 0) return 'solved';
      if (fixedThisRound === 0 && bestAt >= 0) grid[bestAt] = bestVal;
    }
    return 'stuck';
  }

  // Exact re-solve of a region around the violated lines. Unfixes the cells
  // in violated rows/columns (growing the region if the exact search proves
  // it unsatisfiable), then runs exact DFS on the partial grid. Returns
  // true when the grid is now a verified solution.
  regionResolve(): boolean {
    const { w, h } = this.p;
    const tmp = new Uint8Array(MAXN);
    const vrows: number[] = [];
    const vcols: number[] = [];
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) tmp[x] = this.grid[y * w + x];
      if (!sameClue(clueOf(tmp, w), this.p.rows[y])) vrows.push(y);
    }
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) tmp[y] = this.grid[y * w + x];
      if (!sameClue(clueOf(tmp, h), this.p.cols[x])) vcols.push(x);
    }
    if (vrows.length === 0 && vcols.length === 0) return true;
    for (const radius of [0, 1, 2, 4]) {
      const g = this.grid.slice();
      const rowSet = new Set<number>();
      const colSet = new Set<number>();
      for (const y of vrows)
        for (let dy = -radius; dy <= radius; dy++) {
          const yy = y + dy;
          if (yy >= 0 && yy < h) rowSet.add(yy);
        }
      for (const x of vcols)
        for (let dx = -radius; dx <= radius; dx++) {
          const xx = x + dx;
          if (xx >= 0 && xx < w) colSet.add(xx);
        }
      for (const y of rowSet) for (let x = 0; x < w; x++) g[y * w + x] = U;
      for (const x of colSet) for (let y = 0; y < h; y++) g[y * w + x] = U;
      const savedBudget = this.budget;
      this.budget = Math.min(savedBudget, this.work + 80000);
      const ok = this.dfs(g, 0);
      this.budget = savedBudget;
      if (ok && countViolations(this.p, g) === 0) {
        this.grid.set(g);
        return true;
      }
      if (this.work >= savedBudget) break;
    }
    return false;
  }

  solve(): Uint8Array {
    const { w, h } = this.p;
    const big = Math.max(w, h) > 50;
    const totalBudget = this.budget;
    const unfixedCount = (g: Uint8Array): number => {
      let u = 0;
      for (let i = 0; i < g.length; i++) if (g[i] === U) u++;
      return u;
    };
    if (big) {
      // BP first: it is the only method that cracks 60-70 grids.
      this.budget = Math.min(totalBudget, this.work + 260000);
      this.bpSolve(this.grid);
      this.budget = totalBudget;
      if (unfixedCount(this.grid) === 0) {
        if (countViolations(this.p, this.grid) === 0) return this.grid;
        if (this.regionResolve()) return this.grid;
      }
      // Exact fallback with whatever budget is left.
      this.dfs(this.grid, 0);
      return this.grid;
    }
    // Smaller grids: exact search first (fast and reliable there).
    this.dfs(this.grid, 0);
    if (unfixedCount(this.grid) > 0 && this.work < totalBudget) {
      this.bpSolve(this.grid);
      if (
        unfixedCount(this.grid) === 0 &&
        countViolations(this.p, this.grid) === 0
      )
        return this.grid;
      if (unfixedCount(this.grid) === 0) this.regionResolve();
    }
    return this.grid;
  }
}

// Work budgets, counted in line analyses. The whole set must finish far
// inside the 60 s wall on one CPU, so a global budget caps the sum and each
// puzzle keeps a reserve for the ones after it. Big (60-70) puzzles need
// ~90k of BP work each plus region re-solve room, so the total is sized for
// four of them at full cap.
const TOTAL_BUDGET = 2500000;
let remaining = TOTAL_BUDGET;

function budgetFor(p: Puzzle): number {
  const s = Math.max(p.w, p.h);
  if (s <= 30) return 60000;
  if (s <= 50) return 150000;
  return 400000;
}

function gridText(p: Puzzle, grid: Uint8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += grid[y * p.w + x] === F ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(IN).sort();
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const t0 = DEBUG ? Date.now() : 0;
  const p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const left = ids.length - n - 1;
  const budget = Math.max(
    20000,
    Math.min(budgetFor(p), remaining - 120000 * left),
  );
  const solver = new Solver(p, budget);
  const grid = solver.solve();
  remaining -= solver.work;
  if (DEBUG) {
    let unknown = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) unknown++;
    console.error(
      `${id} ${p.w}x${p.h} work=${solver.work} unknown=${unknown} viol=${unknown === 0 ? countViolations(p, grid) : '-'} ms=${Date.now() - t0} remaining=${remaining}`,
    );
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(p, grid));
}
