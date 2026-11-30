-- Prove2me | Theorems.hex_25.hex_54.Thm_Kyprianou_Ch05_weightedOccupationLintegralGenericV1
-- name    : Kyprianou.Ch05.weightedOccupationLintegralGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:56:21.777449+00:00
-- url     : https://prove2.me/theorems/2554a34c-d8ae-4583-9bf9-00b80c1d45be
-- title:
--   Weighted occupation measure integral extension
-- statement:
--   The weighted occupation measure identity for measurable sets extends to all nonnegative measurable functions when the time-integrated integrands are almost everywhere measurable.
-- source:
--   Kyprianou (2006), Chapter 5, occupation measure integration.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedOccupationLintegralGenericV1
    {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Measure E) (W : ℝ → Ω → E) (c : ℝ → ENNReal)
    (hW : ∀ t, AEMeasurable (W t) P)
    (houter : ∀ g : E → ENNReal, Measurable g →
      AEMeasurable (fun t => c t * ∫⁻ w, g (W t w) ∂P) (volume.restrict (Ici (0 : ℝ))))
    (hset : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t in Ici (0 : ℝ), c t * P ((W t) ⁻¹' A) ∂volume)
    (f : E → ENNReal) (hf : Measurable f) :
    (∫⁻ v, f v ∂U) = ∫⁻ t in Ici (0 : ℝ), c t * (∫⁻ w, f (W t w) ∂P) ∂volume := by sorry
