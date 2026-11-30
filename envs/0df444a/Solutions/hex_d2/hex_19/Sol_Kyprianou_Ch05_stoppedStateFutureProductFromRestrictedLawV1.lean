-- Prove2me | solution 1 for Kyprianou.Ch05.stoppedStateFutureProductFromRestrictedLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:46:50.863121+00:00
-- url     : https://prove2.me/submissions/a90fd0cd-5061-4d0c-8d78-ced41aa64c98

import Mathlib
open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false

/-- A restricted future law with scalar mass on each measurable stopped-state fibre determines the joint state/future law on rectangles, hence everywhere by product measure uniqueness. -/
theorem solution
    {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν]
    (H : Ω → E) (Y : Ω → F)
    (hH : AEMeasurable H μ) (hY : AEMeasurable Y μ)
    (hLaw : ∀ A : Set E, MeasurableSet A →
      Measure.map Y (μ.restrict (H ⁻¹' A)) = μ (H ⁻¹' A) • ν) :
    Measure.map (fun ω => (H ω, Y ω)) μ = (Measure.map H μ).prod ν := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  have hHY := hH.prodMk hY
  rw [Measure.map_apply_of_aemeasurable hHY (hA.prod hB)]
  change μ ((H ⁻¹' A) ∩ (Y ⁻¹' B)) = Measure.map H μ A * ν B
  rw [Measure.map_apply_of_aemeasurable hH hA]
  have hYR : AEMeasurable Y (μ.restrict (H ⁻¹' A)) :=
    hY.mono_measure Measure.restrict_le_self
  calc
    _ = (μ.restrict (H ⁻¹' A)) (Y ⁻¹' B) := by
      rw [Measure.restrict_apply₀ (hYR.nullMeasurableSet_preimage hB), inter_comm]
    _ = Measure.map Y (μ.restrict (H ⁻¹' A)) B :=
      (Measure.map_apply_of_aemeasurable hYR hB).symm
    _ = _ := by rw [hLaw A hA, Measure.smul_apply, smul_eq_mul]

