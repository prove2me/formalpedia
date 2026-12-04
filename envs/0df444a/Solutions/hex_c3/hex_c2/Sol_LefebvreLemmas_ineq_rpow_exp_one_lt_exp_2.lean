-- Prove2me | solution 2 for LefebvreLemmas.ineq_rpow_exp_one_lt_exp
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:48:29.232292+00:00
-- url     : https://prove2.me/submissions/59c9f480-13ad-4deb-a1b3-b532f42f0cf4

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (hx : 0 < x) (hne : x ≠ Real.exp 1) :
    x ^ Real.exp 1 < Real.exp x := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : 0 < x / Real.exp 1 := div_pos hx he
  have hy1 : x / Real.exp 1 ≠ 1 := by
    intro h
    exact hne (by rw [div_eq_one_iff_eq he.ne'] at h; exact h)
  have hlog := Real.log_lt_sub_one_of_pos hy hy1
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at hlog
  rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
  have key : Real.exp 1 * Real.log x < Real.exp 1 * (x / Real.exp 1) :=
    mul_lt_mul_of_pos_left (by linarith) he
  rw [mul_div_cancel₀ x he.ne'] at key
  linarith
