-- Prove2me | solution 1 for Noba2021.Bridges.cosineSecondOrderBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:45:56.282161+00:00
-- url     : https://prove2.me/submissions/16692539-7f57-43b3-bf65-240abf61e6e9

import Mathlib
set_option autoImplicit false

theorem solution (z : ℝ) :
    0 ≤ 1 - Real.cos z ∧ 1 - Real.cos z ≤ z ^ 2 / 2 ∧ 1 - Real.cos z ≤ 2 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _),?_,by linarith [Real.neg_one_le_cos z]⟩
  have hs : Real.sin (z/2)^2 ≤ (z/2)^2 := Real.sin_sq_le_sq
  have hsc := Real.sin_sq_add_cos_sq (z/2)
  have hc := Real.cos_two_mul (z/2)
  have hz : 2 * (z/2) = z := by ring
  rw [hz] at hc
  nlinarith
