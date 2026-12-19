-- Prove2me | solution 1 for ChoresWMMS.multiscale_coefficient_division
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:16:13.682953+00:00
-- url     : https://prove2.me/submissions/950c42f7-94b6-4785-af2a-c83d0dddf117

import Mathlib

theorem solution (ρ r P J W : ℝ) (hρ : 1 < ρ) (hr : ρ < r) (hJ : 0 ≤ J)
    (h17 : P * ((1 + Real.log ρ) / ρ - 1 / r) + J / r ≤ W * (1 + Real.log (r / ρ))) :
    0 < (1 + Real.log ρ) / ρ - 1 / r ∧
      P ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) * W := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hc : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
    have h1 : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ0
    have h2 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hr
    linarith
  refine ⟨hc, ?_⟩
  have hJr : 0 ≤ J / r := div_nonneg hJ hr0.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith
