-- Prove2me | solution 2 for GlobalRatioMonotonicity.delta0_H0_coeff_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:39:46.741994+00:00
-- url     : https://prove2.me/submissions/b7acecb9-dd3b-4798-aaa5-a18cfa326f97

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (n : Nat) (hn : 1 ≤ n) :
    4 * (8 * n * n - 6 * n) + 1 ≤ 9 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have hk : 1 ≤ m + 3 := by omega
      have hprev := ih hk
      have hpow : 9 ^ (m + 4) = 9 * 9 ^ (m + 3) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hquad : 4 * (8 * (m + 3 + 1) * (m + 3 + 1) - 6 * (m + 3 + 1)) + 1 ≤
          9 * (4 * (8 * (m + 3) * (m + 3) - 6 * (m + 3)) + 1) := by grind
      omega
