-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_one_add_le_four_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T12:09:06.257055+00:00
-- url     : https://prove2.me/submissions/62474d8d-3846-44ce-bacf-8f48cfb113e9

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) ≤ 4 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      norm_num [Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [pow_succ]
      have hpow : 1 ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      nlinarith
