-- Prove2me | solution 1 for Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:07:20.729473+00:00
-- url     : https://prove2.me/submissions/2bbbc649-e724-499d-b4ee-470d1ad1e017

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_af.hex_b4.Thm_Noba2021_Bridges_bvPositiveDriftImmediatePassage
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hDrift : M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)<0) :
    ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0 := by
  obtain ⟨N,hX,hγ,_,hν,hB,_⟩ := Noba2021.Bridges.reflectedNobaModel M
  let S := {z : ℝ | 1≤|z|}
  let A := {z : ℝ | |z|<1}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
  have hAm : MeasurableSet A := measurableSet_lt measurable_abs measurable_const
  have hBig' : IntegrableOn (fun z : ℝ => |z|) S N.ν := by
    rw [hν,← integrable_indicator_iff hSm,integrable_map_measure
      ((measurable_abs.indicator hSm).aestronglyMeasurable) measurable_neg.aemeasurable]
    apply (integrable_indicator_iff hSm).mpr hBig |>.congr
    exact Eventually.of_forall (fun z => by by_cases h : z∈S <;> simp [Function.comp_def,S] at h ⊢ <;> simp [h])
  have hA : (∫ z in A,z ∂N.ν)=-(∫ z in A,z ∂M.ν) := by
    rw [← integral_indicator hAm,← integral_indicator hAm,hν,← integral_neg]
    have H := integral_map (μ:=M.ν) (φ:=fun z : ℝ => -z)
      (f:=A.indicator (fun z : ℝ => z)) measurable_neg.aemeasurable
      ((measurable_id.indicator hAm).aestronglyMeasurable)
    rw [H]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by by_cases h : z∈A <;> simp [Function.comp_def,A] at h ⊢ <;> simp [h])
  have hp : 0<N.γ-(∫ z in A,z ∂N.ν) := by rw [hγ,hA]; unfold A; linarith
  have H := Noba2021.Bridges.bvPositiveDriftImmediatePassage N (hB.mpr hBV) hBig' hp
  have he (ω : Ω) : firstAbove N.X 0 ω=firstBelow M.X 0 ω := by
    unfold firstAbove firstBelow
    simp only [hX,neg_pos]
  simpa only [he] using H
