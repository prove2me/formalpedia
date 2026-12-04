-- Prove2me | solution 1 for LefebvreLemmas.ineq_rpow_exp_one_lt_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:51.419755+00:00
-- url     : https://prove2.me/submissions/8a6e68bc-0019-4bff-b422-ccad7e025392

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (hx : 0 < x) (hne : x ≠ Real.exp 1) :
    x ^ Real.exp 1 < Real.exp x := by
  have he := Real.exp_pos 1
  have h := Real.log_lt_sub_one_of_pos (div_pos hx he) (fun h => hne ((div_eq_one_iff_eq he.ne').mp h))
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at h
  rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
  apply (lt_div_iff₀ he).mp
  linarith
