-- Prove2me | solution 1 for LefebvreLemmas.ineq_napier
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:46.848044+00:00
-- url     : https://prove2.me/submissions/08fcecc4-be93-4103-bf7c-0b9bff3dfa1d

import Mathlib
set_option autoImplicit false
theorem solution (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    a < (b - a) / (Real.log b - Real.log a) ∧ (b - a) / (Real.log b - Real.log a) < b := by
  have hb := ha.trans hab
  have hd := sub_pos.mpr (Real.log_lt_log ha hab)
  have h₁ := Real.log_lt_sub_one_of_pos (div_pos hb ha) (ne_of_gt ((one_lt_div ha).mpr hab))
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos ha hb) (ne_of_lt ((div_lt_one hb).mpr hab))
  rw [Real.log_div hb.ne' ha.ne'] at h₁
  rw [Real.log_div ha.ne' hb.ne'] at h₂
  constructor
  · apply (lt_div_iff₀ hd).2
    have h := (lt_div_iff₀ ha).1 (show Real.log b - Real.log a + 1 < b / a by linarith)
    nlinarith
  · apply (div_lt_iff₀ hd).2
    have h := (lt_div_iff₀ hb).1 (show Real.log a - Real.log b + 1 < a / b by linarith)
    nlinarith
