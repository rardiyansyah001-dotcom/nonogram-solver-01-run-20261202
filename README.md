# Nonogram solver — make.fun bounty nonogram-solver-01-run-20261202

Fast, correct nonogram solver (Node 22, single `main.ts`). Reads every
`puzzle.txt` under `/input/<id>/` and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row).

## Method

- **Exact line solving** — boolean dynamic programs (`pre`/`suf`) find every
  cell forced in all placements of a row/column clue; incremental propagation
  over dirty lines only, full probing (both trials, agreement intersection),
  and depth-first search branching on the most informative cell. Solves the
  small and medium puzzles exactly.
- **Loopy belief propagation + decimation** (the top-1 scheme) — factor graph
  with cells as variables and clues as factors; per-line log-space weighted
  DP gives factor-to-cell messages in O(n·k); damping 0.5, 4 sweeps per
  decimation round, fix the confident cells in batches, else the single most
  confident cell. This cracks the 60–70 grids the exact search cannot.
- **Exact endgame / repair** — a fully fixed grid is verified against every
  clue; if a grid is invalid, the exact search re-solves a region around the
  violated lines.

Deterministic by construction: no clock, no randomness; every budget is
counted in line analyses, so two runs write byte-identical outputs.

## Local practice score

900,000 / 1,000,000 on the kit practice set (9 of 10 instances solved;
i008, a 60×67 grid, resists both BP decimation and the exact endgame).
Two local executions: 24 s wall each, byte-identical outputs.
