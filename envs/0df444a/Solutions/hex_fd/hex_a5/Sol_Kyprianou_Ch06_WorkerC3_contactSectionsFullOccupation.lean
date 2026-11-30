-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.contactSectionsFullOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:14:59.245696+00:00
-- url     : https://prove2.me/submissions/1fae0373-f0be-4415-a1b4-9ff4aa05915b

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- If contact sections have probabilities arbitrarily close to one on positive
time-measure sets, almost every path has positive contact occupation. -/
theorem solution {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure T) [SFinite ν]
    (C : Set (T × Ω)) (hC : MeasurableSet C)
    (G : ℕ → Set Ω) (hG : Monotone G) (hfull : P (⋃ n, G n) = 1)
    (U : ℕ → Set T) (hU : ∀ n, 0 < ν (U n))
    (hprob : ∀ n t, t ∈ U n → P (G n) ≤ P {w | (t,w) ∈ C}) :
    ∀ᵐ w ∂P, 0 < ν {t | (t,w) ∈ C} := by
  let E : Set Ω := {w | ν {t | (t,w) ∈ C} = 0}
  have hEm : MeasurableSet E := by
    exact measurableSet_eq_fun (measurable_measure_prodMk_right (μ := ν) hC)
      measurable_const
  let P₀ := P.restrict E
  have hzero : (ν.prod P₀) C = 0 := by
    rw [Measure.prod_apply_symm hC]
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right (μ := ν) hC)).mpr
    filter_upwards [ae_restrict_mem hEm] with w hw
    exact hw
  rw [Measure.prod_apply hC] at hzero
  have hAE := (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (ν := P₀) hC)).mp hzero
  have hbound (n : ℕ) : P (G n) ≤ P Eᶜ := by
    have hex : ∃ t ∈ U n, P₀ {w | (t,w) ∈ C} = 0 := by
      by_contra! hh
      have hz : ν {t | ¬ P₀ {w | (t,w) ∈ C} = 0} = 0 := ae_iff.mp hAE
      exact (ne_of_gt (hU n)) (measure_mono_null (fun t ht => hh t ht) hz)
    obtain ⟨t, ht, hz⟩ := hex
    have hm : MeasurableSet {w | (t,w) ∈ C} :=
      hC.preimage (measurable_const.prodMk measurable_id)
    have hn : P ({w | (t,w) ∈ C} ∩ E) = 0 := by
      rwa [Measure.restrict_apply hm] at hz
    refine (hprob n t ht).trans (measure_mono_ae ?_)
    have he : ∀ᵐ w ∂P, w ∉ ({w | (t,w) ∈ C} ∩ E) := by
      rw [ae_iff]
      change P {w | ¬ w ∉ ({w | (t,w) ∈ C} ∩ E)} = 0
      simpa only [not_not, Set.setOf_mem_eq] using hn
    filter_upwards [he] with w hw hc
    exact fun h => hw ⟨hc,h⟩
  rw [hG.measure_iUnion] at hfull
  have hOne : (1 : ℝ≥0∞) ≤ P Eᶜ := by
    rw [← hfull]
    exact iSup_le hbound
  have hEq : P Eᶜ = 1 := le_antisymm (by simpa using measure_mono (μ := P) (Set.subset_univ Eᶜ)) hOne
  have hz : P E = 0 := by
    have h := measure_compl hEm.compl (measure_ne_top P Eᶜ)
    rw [hEq, measure_univ, tsub_self] at h
    simpa only [compl_compl] using h
  rw [ae_iff]
  simpa only [not_lt, nonpos_iff_eq_zero] using hz
