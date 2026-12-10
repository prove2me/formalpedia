-- Prove2me | solution 1 for YM192Core.thm5_b12_and_b23_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:43:02.926006+00:00
-- url     : https://prove2.me/submissions/a9fdeb39-55c2-4edb-982b-17e157f3b159

import Mathlib

theorem solution (N : Nat) :
    (2 * (2 * (N * N)) = 4 * (N * N))
    ∧ ((N + 2) * (N * (N + 2)) + (N * N + 3 * N + 3) = (N + 1) * ((N + 1) * (N + 3))) := by
  constructor <;> ring
