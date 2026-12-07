-- Prove2me | solution 2 for AvramDividend.Classical.avram_bv_residual10_finite_coordinate_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:12.120127+00:00
-- url     : https://prove2.me/submissions/aeb13d55-642e-4b04-90ed-9e59fb8dc8ca

import Mathlib

open MeasureTheory Set
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (n : ℕ) (a : Ω → ℕ → ℝ)
    (ha : ∀ i, Measurable (fun ω => a ω i)) (K : ℝ) :
    MeasurableSet {ω : Ω | ∀ i ∈ Finset.range (n + 1), abs (a ω i) ≤ K} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
