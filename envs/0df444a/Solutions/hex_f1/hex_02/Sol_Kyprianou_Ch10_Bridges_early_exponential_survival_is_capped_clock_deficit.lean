-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.early_exponential_survival_is_capped_clock_deficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:14.516753+00:00
-- url     : https://prove2.me/submissions/e30cf758-cd49-4ce9-b1a3-ac275aef131c

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q) (ht : 0 < t) :
    (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} -
      (expClockProduct μ q) {p : Ω × ℝ | (t : ℝ) < p.2 ∧
        (Real.toNNReal p.2 : Mass) < τ p.1} =
      1 - ∫⁻ w, expNegMass q (min (t : Mass) (τ w)) ∂μ := by
  let ν := expClockProduct μ q
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hqR
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (expMeasure (q : ℝ))))
  let S := {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1}
  let D := {p : Ω × ℝ | (t : ℝ) < p.2 ∧ p ∈ S}
  let B := {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < min (t : Mass) (τ p.1)}
  have hS : MeasurableSet S := measurableSet_lt
    (ENNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_snd))
    (hτ.comp measurable_fst)
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter hS
  have hsub : D ⊆ S := fun _ hw => hw.2
  have hAtom : expMeasure (q : ℝ) {(t : ℝ)} = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hAE : ∀ᵐ p ∂ν, p.2 ≠ (t : ℝ) := by
    rw [ae_iff]
    have he : {p : Ω × ℝ | ¬ p.2 ≠ (t : ℝ)} = (univ : Set Ω) ×ˢ {(t : ℝ)} := by
      ext p; simp
    rw [he,show ν = μ.prod (expMeasure (q : ℝ)) from rfl,Measure.prod_prod,hAtom,mul_zero]
  have hcap : S \ D =ᵐ[ν] B := by
    filter_upwards [hAE] with p hp
    apply propext
    have hlt : Real.toNNReal p.2 < t ↔ p.2 < (t : ℝ) := by
      by_cases hr : 0 ≤ p.2
      · exact Real.toNNReal_lt_iff_lt_coe hr
      · have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        simp [Real.toNNReal_of_nonpos (le_of_not_ge hr), ht, (lt_of_not_ge hr).trans ht']
    change ((p ∈ S) ∧ ¬ ((t : ℝ) < p.2 ∧ p ∈ S)) ↔
      ((Real.toNNReal p.2 : Mass) < min (t : Mass) (τ p.1))
    rw [lt_min_iff,ENNReal.coe_lt_coe,hlt]
    change ((p ∈ S) ∧ ¬ ((t : ℝ) < p.2 ∧ p ∈ S)) ↔ (p.2 < (t : ℝ) ∧ p ∈ S)
    constructor
    · rintro ⟨hs,hn⟩
      exact ⟨lt_of_le_of_ne (le_of_not_gt (fun hh => hn ⟨hh,hs⟩)) hp,hs⟩
    · rintro ⟨hh,hs⟩
      exact ⟨hs,fun hn => hh.not_ge hn.1.le⟩
  change ν S - ν D = _
  calc
    ν S - ν D = ν (S \ D) := (measure_sdiff hsub hD.nullMeasurableSet (measure_ne_top ν D)).symm
    _ = ν B := measure_congr hcap
    _ = _ := Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace
      μ _ (measurable_const.min hτ) q hq
