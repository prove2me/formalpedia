-- Prove2me | solution 1 for Mata2024.Bridges.clockRealHorizonLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:13:03.285023+00:00
-- url     : https://prove2.me/submissions/ca77e368-c9a0-490c-98e4-287687e0947d

import Theorems.hex_80.hex_fa.Thm_Mata2024_Bridges_scaledExponentialFromTails
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ≥0) (hT : Measurable T) (r : ℝ) (hr : 0 < r)
    (ht : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ)))) :
    P.map (fun ω => (T ω:ℝ)) = expMeasure r := by
  let R (ω : Ω) : ℝ := T ω
  have hm : Measurable R := measurable_coe_nnreal_real.comp hT
  letI : IsProbabilityMeasure (P.map R) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have h := Mata2024.Bridges.scaledExponentialFromTails (P.map R) r hr
  have H (t : ℝ) (ht₀ : 0 ≤ t) :
      P.map R (Ioi t) = P.map R univ * ENNReal.ofReal (Real.exp (-r*t)) := by
    rw [measure_univ,one_mul,Measure.map_apply hm measurableSet_Ioi]
    have he : R ⁻¹' Ioi t = {ω | t.toNNReal < T ω} := by
      ext ω
      change t < (T ω:ℝ) ↔ t.toNNReal < T ω
      simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht₀]
    rw [he,ht,Real.coe_toNNReal _ ht₀]
  simpa only [R,measure_univ,one_smul] using h H
