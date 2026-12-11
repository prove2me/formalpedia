-- Prove2me | solution 1 for GlobalRatioMonotonicity.delta0_H0_coeff_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:38:51.914536+00:00
-- url     : https://prove2.me/submissions/bf29017a-5a08-4eac-9e73-1e719653c049

import Mathlib.Tactic
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (n : Nat) (hn : 1 ≤ n) :
    4 * (8 * n * n - 6 * n) + 1 ≤ 9 ^ n := by
  have key : ∀ n : Nat, 32 * (n * n) + 1 ≤ 9 ^ n + 24 * n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have := Nat.le_mul_self k
      nlinarith
  have h := key n
  have h6 : n ≤ n * n := Nat.le_mul_self n
  have e : 8 * n * n = 8 * (n * n) := by ring
  rw [e]
  omega
