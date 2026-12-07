-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:56:22.129649+00:00
-- url     : https://prove2.me/submissions/921ccc16-6aea-468d-a351-2ef2d7556135

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

private theorem section_probability (q : Time) (hq : 0 < q) (s : Mass) :
    expMeasure (q : ℝ) {r : ℝ | (Real.toNNReal r : Mass) < s} = 1 - expNegMass q s := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hq'
  by_cases hs : s = ⊤
  · subst s
    simp [expNegMass, ENNReal.coe_lt_top]
  by_cases hz : s = 0
  · subst s
    simp [expNegMass]
  let d : Time := s.toNNReal
  have hd : (d : Mass) = s := ENNReal.coe_toNNReal hs
  have hd0 : 0 < d := by
    exact ENNReal.coe_pos.mp (by rw [hd]; exact pos_iff_ne_zero.mpr hz)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hset : {r : ℝ | (Real.toNNReal r : Mass) < s} = Iio (d : ℝ) := by
    ext r
    rw [← hd]
    simp only [mem_ofPred_eq, mem_Iio, ENNReal.coe_lt_coe]
    by_cases hr : 0 ≤ r
    · exact Real.toNNReal_lt_iff_lt_coe hr
    · simp [Real.toNNReal_of_nonpos (le_of_not_ge hr),hd0,(lt_of_not_ge hr).trans hdR]
  have hn : expMeasure (q : ℝ) {(d : ℝ)} = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
    simp
  rw [hset, measure_congr (Iio_ae_eq_Iic' hn)]
  have h := cdf_expMeasure_eq hq' (d : ℝ)
  rw [cdf_eq_real, if_pos hdR.le] at h
  have hC : expMeasure (q : ℝ) (Iic (d : ℝ)) =
      ENNReal.ofReal (1 - Real.exp (-((q : ℝ) * (d : ℝ)))) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal h
  have hE : Real.exp (-((q : ℝ) * (d : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg hdR.le))
  rw [hC, expNegMass, if_neg hs, ← hd, ENNReal.coe_toReal]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_sub 1 (Real.exp_pos (-((q : ℝ) * (d : ℝ)))).le

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : Ω → Mass) (hτ : Measurable τ)
    (q : Time) (hq : 0 < q) :
    (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} =
      1 - ∫⁻ w, expNegMass q (τ w) ∂μ := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hq'
  have hS : MeasurableSet {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} :=
    measurableSet_lt (ENNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp measurable_snd)) (hτ.comp measurable_fst)
  rw [expClockProduct, Measure.prod_apply hS]
  calc
    _ = ∫⁻ w, (1 : Mass) - expNegMass q (τ w) ∂μ := by
      apply lintegral_congr
      intro w
      exact section_probability q hq (τ w)
    _ = _ := by
      have hMeas : Measurable (fun w => expNegMass q (τ w)) := by
        change Measurable (expNegMass q ∘ τ)
        apply Measurable.comp _ hτ
        unfold expNegMass
        exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
      have hle (w : Ω) : expNegMass q (τ w) ≤ 1 := by
        unfold expNegMass
        split
        · exact zero_le_one
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)))
      have hfin : (∫⁻ w, expNegMass q (τ w) ∂μ) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using
          (lintegral_mono (μ := μ) (g := fun _ => (1 : Mass)) hle))
      rw [lintegral_sub hMeas hfin (Eventually.of_forall hle)]
      simp
