-- Prove2me | solution 1 for Mata2024.Bridges.hazardDiscountAtSplit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:37:35.73157+00:00
-- url     : https://prove2.me/submissions/1033943f-3a57-44e7-8109-aabe28747384

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (q : ℝ → ℝ) (hq : LocallyIntegrable q volume)
    (s t : ℝ) :
    Real.exp (-(∫ u in (0:ℝ)..(s+t),q u)) =
      Real.exp (-(∫ u in (0:ℝ)..s,q u))*Real.exp (-(∫ u in (0:ℝ)..t,q (s+u))) := by
  have h1 : IntervalIntegrable q volume 0 s := (by rw [intervalIntegrable_iff]; exact (hq.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have h2 : IntervalIntegrable q volume s (s+t) := (by rw [intervalIntegrable_iff]; exact (hq.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  rw [← Real.exp_add, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_comp_add_left (f := q) s]
  simp only [add_zero]
  congr 1
  ring
