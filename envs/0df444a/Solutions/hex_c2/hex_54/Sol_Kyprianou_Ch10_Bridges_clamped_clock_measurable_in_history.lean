-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clamped_clock_measurable_in_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:19:43.445381+00:00
-- url     : https://prove2.me/submissions/ac4d5ba8-06c2-43b2-9deb-ece8c9cae175

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (r : ℝ≥0) :
    @Measurable Ω ℝ≥0∞ (F r) inferInstance (fun w => min (σ w) (r : ℝ≥0∞)) := by
  apply measurable_of_Iio
  intro b
  by_cases hb : (r : ℝ≥0∞) < b
  · have he : (fun w => min (σ w) (r : ℝ≥0∞)) ⁻¹' Iio b = univ := by
      ext w
      simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact (min_le_right _ _).trans_lt hb
    rw [he]
    exact MeasurableSet.univ
  · have hbr := le_of_not_gt hb
    have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hbr
    have hcoe := ENNReal.coe_toNNReal hfin
    have hR : b.toNNReal ≤ r := ENNReal.coe_le_coe.mp (hcoe ▸ hbr)
    have he : (fun w => min (σ w) (r : ℝ≥0∞)) ⁻¹' Iio b = {w | σ w < (b.toNNReal : ℝ≥0∞)} := by
      ext w
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq, hcoe, min_lt_iff, hb, or_false]
    rw [he]
    exact hF hR _ (hσ _)
