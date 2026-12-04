-- Prove2me | solution 1 for positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:55:11.867989+00:00
-- url     : https://prove2.me/submissions/5f207ec7-7b40-4b5d-866d-6f7995d665fa

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure W) [IsProbabilityMeasure R]
    (term : Ω → Option ExcursionMarkV2) (J : W → Option ExcursionMarkV2) (T : W → WithTop NNReal)
    (hTerm : Measurable term) (hJ : Measurable J)
    (q : ℝ) (hq : 0 < q) (ν : Measure ExcursionMarkV2)
    (hmass : ν univ = ENNReal.ofReal q)
    (hν : ∀ B, MeasurableSet B → ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B})
    (hR : ∀ t : NNReal, ∀ B, MeasurableSet B →
      R {w | (t : WithTop NNReal) < T w ∧ J w ∈ Option.some '' B} =
        ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * (ν B / ν univ)) :
    ∀ t : NNReal, ∀ C : Set (Option ExcursionMarkV2), MeasurableSet C →
      R {w | (t : WithTop NNReal) < T w ∧ J w ∈ C} =
        ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * P {w | term w ∈ C} := by
  classical
  let U := Option.some '' (univ : Set ExcursionMarkV2)
  have hU : MeasurableSet U := excursionSomeMeasurableEmbeddingV9.measurableSet_image.mpr MeasurableSet.univ
  have hq0 : ENNReal.ofReal q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hq)
  have hqf : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have ratio (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      ν B / ν univ = P {w | term w ∈ Option.some '' B} := by
    rw [hν B hB, hmass, div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal q * (ENNReal.ofReal q)⁻¹) * P {w | term w ∈ Option.some '' B} := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hq0 hqf,one_mul]
  have rone : ν univ / ν univ = 1 := by rw [hmass,div_eq_mul_inv,ENNReal.mul_inv_cancel hq0 hqf]
  have pact : P {w | term w ∈ U} = 1 := (ratio univ MeasurableSet.univ).symm.trans rone
  have pref : R {w | J w ∈ U} = 1 := by
    apply le_antisymm prob_le_one
    have le : R {w | ((0:NNReal):WithTop NNReal) < T w ∧ J w ∈ U} ≤ R {w | J w ∈ U} :=
      measure_mono (fun w hw => hw.2)
    change R {w | ((0:NNReal):WithTop NNReal) < T w ∧ J w ∈ Option.some '' univ} ≤ R {w | J w ∈ U} at le
    rw [hR 0 univ MeasurableSet.univ,rone] at le
    simpa using le
  have hae : ∀ᵐ w ∂ P, term w ∈ U := (mem_ae_iff_prob_eq_one (hTerm hU)).mpr pact
  have hre : ∀ᵐ w ∂ R, J w ∈ U := (mem_ae_iff_prob_eq_one (hJ hU)).mpr pref
  intro t C hC
  let B := Option.some ⁻¹' C
  have hB : MeasurableSet B := excursionSomeMeasurableEmbeddingV9.measurable hC
  have he (x : Option ExcursionMarkV2) (hx : x ∈ U) : x ∈ C ↔ x ∈ Option.some '' B := by
    rcases hx with ⟨a,_,rfl⟩
    simp [B]
  have ea : {w | term w ∈ C} =ᵐ[P] {w | term w ∈ Option.some '' B} :=
    hae.mono fun w hw => propext (he (term w) hw)
  have er : {w | (t:WithTop NNReal) < T w ∧ J w ∈ C} =ᵐ[R]
      {w | (t:WithTop NNReal) < T w ∧ J w ∈ Option.some '' B} :=
    hre.mono fun w hw => propext (and_congr_right fun _ => he (J w) hw)
  rw [measure_congr er,measure_congr ea,hR t B hB,ratio B hB]
