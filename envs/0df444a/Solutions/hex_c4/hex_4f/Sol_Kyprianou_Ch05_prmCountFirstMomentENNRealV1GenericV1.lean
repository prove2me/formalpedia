-- Prove2me | solution 1 for Kyprianou.Ch05.prmCountFirstMomentENNRealV1GenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:52.12585+00:00
-- url     : https://prove2.me/submissions/2d8bd16b-c49a-4e6e-a415-414282da674b

import Theorems.hex_c0.hex_9c.Thm_Kyprianou_ProofPreparation_poisson_lintegral_nat_count
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

/-- Generic mark-space extension: prmCountFirstMomentENNRealV1. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure E) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (S : Set (ℝ × E)) (hS : MeasurableSet S) :
    ∫⁻ ω, N.N ω S ∂P = LevyStochCalc.Poisson.referenceIntensity ν S := by
  by_cases h : LevyStochCalc.Poisson.referenceIntensity ν S = ⊤
  · rw [h, lintegral_congr_ae (N.infinite_at_infinite_intensity hS h)]
    simp
  · have hm := N.measurable_eval hS
    have hc : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
    have h1 : ∫⁻ ω, N.N ω S ∂P = ∫⁻ x, x ∂(P.map (fun ω => N.N ω S)) :=
      (lintegral_map measurable_id hm).symm
    rw [h1, N.poisson_law hS h, LevyStochCalc.Poisson.poissonMeasureENN,
      lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hc,
      Kyprianou.ProofPreparation.poisson_lintegral_nat_count, ENNReal.coe_toNNReal h]
