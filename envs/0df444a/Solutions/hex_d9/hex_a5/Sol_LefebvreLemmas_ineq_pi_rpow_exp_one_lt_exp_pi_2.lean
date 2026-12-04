-- Prove2me | solution 2 for LefebvreLemmas.ineq_pi_rpow_exp_one_lt_exp_pi
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:48:19.306771+00:00
-- url     : https://prove2.me/submissions/a84db431-9bcc-4a79-9fd3-e7ba5d80d391

import Mathlib

set_option autoImplicit false

theorem solution : Real.pi ^ Real.exp 1 < Real.exp Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hne : Real.pi ≠ Real.exp 1 := by
    have h1 := Real.pi_gt_three
    have h2 := Real.exp_one_lt_d9
    intro h
    rw [h] at h1
    linarith
  have hy : 0 < Real.pi / Real.exp 1 := div_pos hpi he
  have hy1 : Real.pi / Real.exp 1 ≠ 1 := by
    intro h
    exact hne (by rw [div_eq_one_iff_eq he.ne'] at h; exact h)
  have hlog := Real.log_lt_sub_one_of_pos hy hy1
  rw [Real.log_div hpi.ne' he.ne', Real.log_exp] at hlog
  rw [Real.rpow_def_of_pos hpi, Real.exp_lt_exp]
  have key : Real.exp 1 * Real.log Real.pi < Real.exp 1 * (Real.pi / Real.exp 1) :=
    mul_lt_mul_of_pos_left (by linarith) he
  rw [mul_div_cancel₀ Real.pi he.ne'] at key
  linarith
