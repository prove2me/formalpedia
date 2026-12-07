-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:16:29.842256+00:00
-- url     : https://prove2.me/submissions/5b283b46-2e9c-4188-8032-899b9f485a89

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
open Kyprianou.Ch10
open scoped NNReal ENNReal

private theorem finite_measure_nonnegative_laplace_derivative
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hn : ∀ w, 0 ≤ X w)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun w => (-X w) * Real.exp (-(a * X w))) μ ∧
    HasDerivAt (fun q => ∫ w, Real.exp (-(q * X w)) ∂μ)
      (∫ w, (-X w) * Real.exp (-(a * X w)) ∂μ) a := by
  let F : ℝ → Ω → ℝ := fun q w => Real.exp (-(q * X w))
  let F' : ℝ → Ω → ℝ := fun q w => (-X w) * F q w
  have hmf (q : ℝ) : Measurable (F q) := ((hm.const_mul q).neg).exp
  have hma : Integrable (F a) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hmf a).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ha.le (hn w))
  change Integrable (F' a) μ ∧ HasDerivAt (fun q => ∫ w, F q w ∂μ) (∫ w, F' a w ∂μ) a
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (a/2)) (F' := F')
    (bound := fun _ => Real.exp (-1) / (a/2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun q => (hmf q).aestronglyMeasurable) hma
    (hm.neg.mul (hmf a)).aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards [] with w q hq
    have hpos : 0 < a/2 := by positivity
    have hx := hn w
    have he : F q w ≤ Real.exp (-((a/2) * X w)) := by
      exact Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hq) hx))
    have hb := Real.mul_exp_neg_le_exp_neg_one ((a/2) * X w)
    change ‖(-X w) * F q w‖ ≤ _
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hx, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left he hx).trans ((le_div_iff₀ hpos).mpr ?_)
    rw [show X w * Real.exp (-((a/2) * X w)) * (a/2) =
      ((a/2) * X w) * Real.exp (-((a/2) * X w)) by ring]
    exact hb
  · filter_upwards [] with w q _
    change HasDerivAt (fun z => Real.exp (-(z * X w))) ((-X w) * Real.exp (-(q * X w))) q
    rw [mul_comm (-X w)]
    simpa only [one_mul, id_eq, Pi.neg_apply] using (((hasDerivAt_id q).mul_const (X w)).neg.exp)


theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (t : Time) (a : ℝ) (ha : 0 < a)
    (hmass : 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤}) :
    ∃ d > 0, HasDerivAt (fun q : ℝ => (u t q.toNNReal : ℝ)) d a ∧
      d ≤ (Real.exp (-1) / a) * Real.exp (u t a.toNNReal : ℝ) := by
  letI := Y.probability 1
  let S := {w | Y.process t w ≠ ⊤}
  have hS : MeasurableSet S := ((measurableSet_singleton ⊤).preimage
    (Y.measurable_coordinate t)).compl
  let μ := (Y.law 1).restrict S
  let X := fun w => (Y.process t w).toReal
  have hX : Measurable X := ENNReal.measurable_toReal.comp (Y.measurable_coordinate t)
  have hnn (w : Ω) : 0 ≤ X w := ENNReal.toReal_nonneg
  let A := fun q : ℝ => ∫ w, Real.exp (-(q * X w)) ∂μ
  obtain ⟨hi, hD⟩ := finite_measure_nonnegative_laplace_derivative μ X hX hnn a ha
  let P := fun w => X w * Real.exp (-(a * X w))
  have hPi : Integrable P μ := by
    simpa only [P, neg_mul, neg_neg] using! (show Integrable (fun w => -((-X w) * Real.exp (-(a * X w)))) μ from hi.neg)
  have hPn : 0 ≤ P := fun w => mul_nonneg (hnn w) (Real.exp_pos _).le
  have hPos : 0 < ∫ w, P w ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hPn hPi]
    have hPm : Measurable P := hX.mul ((hX.const_mul a).neg.exp)
    change 0 < (Y.law 1).restrict S (Function.support P)
    rw [Measure.restrict_apply (measurableSet_support hPm)]
    refine hmass.trans_le (measure_mono ?_)
    intro w hw
    change Y.process t w ∈ Ioo 0 ⊤ at hw
    have hp : 0 < X w := ENNReal.toReal_pos hw.1.ne' hw.2.ne
    exact ⟨(mul_pos hp (Real.exp_pos _)).ne', hw.2.ne⟩
  have hE (q : ℝ) (hq : 0 ≤ q) : A q = Real.exp (-(u t q.toNNReal : ℝ)) := by
    have hKernel : Measurable (fun w => expNegMass q.toNNReal (Y.process t w)) := by
      unfold expNegMass
      exact Measurable.ite ((measurableSet_singleton ⊤).preimage (Y.measurable_coordinate t))
        measurable_const (ENNReal.measurable_ofReal.comp ((hX.const_mul _).neg.exp))
    have hFinite : ∀ᵐ w ∂Y.law 1, expNegMass q.toNNReal (Y.process t w) < ∞ :=
      Eventually.of_forall fun w => by unfold expNegMass; split <;> simp
    have hiR := integral_toReal hKernel.aemeasurable hFinite
    have hUnit := hu 1 t q.toNNReal
    simp only [expNegMass, ENNReal.coe_one, ENNReal.one_ne_top, if_false,
      ENNReal.toReal_one, mul_one] at hUnit
    have hh : (∫⁻ w, expNegMass q.toNNReal (Y.process t w) ∂Y.law 1).toReal =
        Real.exp (-(u t q.toNNReal : ℝ)) := by
      change (laplace Y 1 t q.toNNReal).toReal = _
      rw [hUnit, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hh] at hiR
    change (∫ w in S, Real.exp (-(q * X w)) ∂Y.law 1) = _
    rw [← hiR, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with w
    change S.indicator (fun w => Real.exp (-(q * X w))) w = _
    by_cases he : Y.process t w = ⊤
    · have hs : w ∉ S := fun h => h he
      rw [indicator_of_notMem hs]
      simp [expNegMass, he]
    · have hs : w ∈ S := he
      rw [indicator_of_mem hs]
      simp only [expNegMass, he, if_false, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.coe_toNNReal _ hq, X]
  have hAa : 0 < A a := by rw [hE a ha.le]; positivity
  have hDN : HasDerivAt A (-(∫ w, P w ∂μ)) a := by
    simpa only [P, neg_mul, integral_neg] using hD
  have hlog := (hDN.log hAa.ne').neg
  let d := -(-(∫ w, P w ∂μ) / A a)
  refine ⟨d, neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hPos) hAa), ?_, ?_⟩
  · apply hlog.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha] with q hq
    change _ = -(Real.log (A q))
    rw [hE q (le_of_lt hq), Real.log_exp, neg_neg]
  · let C := Real.exp (-1) / a
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hn : ∀ᵐ w ∂μ, ‖P w‖ ≤ C := Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hPn w)]
      apply (le_div_iff₀ ha).mpr
      change X w * Real.exp (-(a * X w)) * a ≤ _
      rw [show X w * Real.exp (-(a * X w)) * a =
        (a * X w) * Real.exp (-(a * X w)) by ring]
      exact Real.mul_exp_neg_le_exp_neg_one (a * X w)
    have hM : μ.real univ ≤ 1 := by
      change ((Y.law 1).restrict S univ).toReal ≤ 1
      rw [Measure.restrict_apply_univ, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hI : (∫ w, P w ∂μ) ≤ C := by
      calc
        _ ≤ ‖∫ w, P w ∂μ‖ := le_abs_self _
        _ ≤ C * μ.real univ := norm_integral_le_of_norm_le_const hn
        _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hC
    change -(-(∫ w, P w ∂μ) / A a) ≤ C * _
    rw [neg_div, neg_neg, div_eq_mul_inv, hE a ha.le, ← Real.exp_neg, neg_neg]
    exact mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le
