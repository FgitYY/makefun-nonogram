# makefun-nonogram

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/FgitYY/makefun-nonogram/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/FgitYY/makefun-nonogram/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in a single dependency-free Node file. Each line is solved exactly with a forward/backward reachable-state DP over block placements (transitions precomputed per clue), and forced cells are propagated through a work queue to a fixed point. On top of that sit probing (try both values of promising cells, keep contradictions and common consequences) and a backtracking search that branches on the line with the fewest unknowns — multi-way over its placements when there are few, otherwise on its most certain cell by counting-DP probability. If search stalls, a block-shift simulated-annealing local search (rows always clue-valid, cost = exact min-flips DP distance per column, with large-neighborhood row resampling) produces a hint grid that guides a final search phase. Everything is deterministic: budgets are work counters, never wall-clock or randomness, so repeated runs are byte-identical. Locally it solves 5/10 practice puzzles (all up to 30x24 plus the 49x40) in about 16 seconds for the full set.

owner=FgitYY
repo=makefun-nonogram
referral_code=c6jkt78n

## Run it

```sh
node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=c6jkt78n&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
