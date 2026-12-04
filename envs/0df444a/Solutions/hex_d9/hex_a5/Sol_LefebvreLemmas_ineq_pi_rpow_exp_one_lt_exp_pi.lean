-- Prove2me | solution 1 for LefebvreLemmas.ineq_pi_rpow_exp_one_lt_exp_pi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:13.862497+00:00
-- url     : https://prove2.me/submissions/00651b72-1541-4cf1-90a4-a94501b25cf4

import Mathlib
set_option autoImplicit false
theorem solution : Real.pi ^ Real.exp 1 < Real.exp Real.pi := by
  have hx := Real.pi_pos
  have hne : Real.pi ≠ Real.exp 1 := ne_of_gt (Real.exp_one_lt_three.trans Real.pi_gt_three)
  have he := Real.exp_pos 1
  have h := Real.log_lt_sub_one_of_pos (div_pos hx he) (fun h => hne ((div_eq_one_iff_eq he.ne').mp h))
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at h
  rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
  apply (lt_div_iff₀ he).mp
  linarith
