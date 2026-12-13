-- Prove2me | solution 1 for KLP2012.Bridges.cumulativeRateRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:31.2797+00:00
-- url     : https://prove2.me/submissions/455aa270-f0e4-476c-90ce-c24c60655d92

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l) :
    ∀ ω, (∀ s t : ℝ≥0, s≤t →
      0≤cumulative l t ω-cumulative l s ω ∧
      cumulative l t ω-cumulative l s ω≤δ*((t:ℝ)-(s:ℝ))) ∧
      LipschitzWith δ.toNNReal (fun t=>cumulative l t ω) := by
  intro ω
  let f (r : ℝ) := l r.toNNReal ω
  have hm : Measurable f := hl.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hδ : 0≤δ := ((hl.2.1 0 ω).1.trans (hl.2.1 0 ω).2)
  have hI (s t : ℝ) : IntervalIntegrable f volume s t := by
    rw [intervalIntegrable_iff]
    apply (integrableOn_const (C:=δ) ((by rw [uIoc]; exact measure_Ioc_lt_top.ne) : (volume : Measure ℝ) (uIoc s t) ≠ ⊤)).mono' hm.aestronglyMeasurable
    filter_upwards [] with r
    rw [Real.norm_eq_abs,abs_of_nonneg (hl.2.1 _ ω).1]
    exact (hl.2.1 _ ω).2
  have hStep (s t : ℝ≥0) (h : s≤t) :
      0≤cumulative l t ω-cumulative l s ω ∧ cumulative l t ω-cumulative l s ω≤δ*((t:ℝ)-(s:ℝ)) := by
    have h' : (s:ℝ)≤(t:ℝ) := NNReal.coe_le_coe.mpr h
    have e := intervalIntegral.integral_add_adjacent_intervals (hI 0 s) (hI s t)
    change (0≤(∫ r in (0:ℝ)..(t:ℝ),f r)-(∫ r in (0:ℝ)..(s:ℝ),f r)) ∧
      ((∫ r in (0:ℝ)..(t:ℝ),f r)-(∫ r in (0:ℝ)..(s:ℝ),f r)≤δ*((t:ℝ)-(s:ℝ)))
    rw [←e,add_sub_cancel_left]
    refine ⟨intervalIntegral.integral_nonneg h' (fun r _=>(hl.2.1 _ ω).1),?_⟩
    have he := intervalIntegral.integral_mono_on h' (hI s t)
      (intervalIntegrable_const (c:=δ)) (fun r _=>(hl.2.1 _ ω).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using he
  refine ⟨hStep,LipschitzWith.of_dist_le_mul ?_⟩
  intro s t
  by_cases h : s≤t
  · obtain ⟨hn,hb⟩ := hStep s t h
    rw [dist_comm (cumulative l s ω),Real.dist_eq,abs_of_nonneg hn,dist_comm s t,
      NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),Real.coe_toNNReal δ hδ]
    exact hb
  · obtain ⟨hn,hb⟩ := hStep t s (le_of_not_ge h)
    rw [Real.dist_eq,abs_of_nonneg hn,NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge h))),Real.coe_toNNReal δ hδ]
    exact hb
