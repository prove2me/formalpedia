-- Prove2me | solution 1 for positiveDilationPreservesRawLevyInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:33:06.828589+00:00
-- url     : https://prove2.me/submissions/a2275c99-85af-4bd6-9d46-2905fbc94d11

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem scaleTruncatedQuadraticPointwiseV1 (r x : ℝ) :
    min 1 ((r*x)^2) ≤ max 1 (r^2) * min 1 (x^2) := by
  by_cases h : x^2 ≤ 1
  · rw [min_eq_right h,mul_pow]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x))
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

private theorem scaleTruncatedFirstMomentCorrectionBoundV1 (r x : ℝ) (hr : 0 < r) :
    let T (z : ℝ) := if |z| < 1 then z else 0
    |T (r*x)-r*T x| ≤ max 1 (r^2) * min 1 (x^2) := by
  let C := max (1:ℝ) (r^2)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  let T (z : ℝ) := if |z| < 1 then z else 0
  change |T (r*x)-r*T x| ≤ C*min 1 (x^2)
  by_cases hx : |x| < 1 <;> by_cases hy : |r*x| < 1
  · simpa only [T,if_pos hx,if_pos hy,sub_self,abs_zero] using
      (mul_nonneg hC (le_min zero_le_one (sq_nonneg x)))
  · simp only [T,if_neg hy,if_pos hx,zero_sub,abs_neg,abs_mul,abs_of_pos hr]
    have hS : x^2 ≤ 1 := by
      have hD := mul_nonneg (sub_nonneg.mpr hx.le) (by positivity : 0 ≤ 1+|x|)
      nlinarith [sq_abs x]
    rw [min_eq_right hS]
    have h0 : 0 ≤ r*|x| := mul_nonneg hr.le (abs_nonneg x)
    have h1 : 1 ≤ r*|x| := by simpa only [abs_mul,abs_of_pos hr] using (le_of_not_gt hy : 1 ≤ |r*x|)
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    rw [mul_one,← pow_two,mul_pow,sq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x))
  · simp only [T,if_pos hy,if_neg hx,mul_zero,sub_zero]
    have hS : 1 ≤ x^2 := by
      have hD := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hx))
        (by positivity : 0 ≤ |x|+1)
      nlinarith [sq_abs x]
    rw [min_eq_left hS,mul_one]
    exact hy.le.trans (le_max_left _ _)
  · simpa only [T,if_neg hx,if_neg hy,mul_zero,sub_zero,abs_zero] using
      (mul_nonneg hC (le_min zero_le_one (sq_nonneg x)))

theorem solution (ν : Measure ℝ)
    (h0 : ν {0} = 0)
    (hν : (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂ν) < ⊤)
    (r : ℝ) (hr : 0 < r) :
    let μ := ν.map (fun z : ℝ => r*z)
    let T (z : ℝ) := if |z| < 1 then z else 0
    μ {0} = 0 ∧ (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂μ) < ⊤ ∧
      Integrable (fun z : ℝ => T (r*z)-r*T z) ν := by
  let T (z : ℝ) := if |z| < 1 then z else 0
  let k (z : ℝ) := ENNReal.ofReal (min 1 (z^2))
  let C := max 1 (r^2)
  have hk : Measurable k := by unfold k; fun_prop
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hrM : Measurable (fun z : ℝ => r*z) := by fun_prop
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_apply hrM (measurableSet_singleton _)]
    have he : (fun z : ℝ => r*z) ⁻¹' ({0}:Set ℝ) = {0} := by ext z; simp [hr.ne']
    rw [he,h0]
  · change (∫⁻ z : ℝ, k z ∂(ν.map (fun z : ℝ => r*z))) < ⊤
    rw [lintegral_map hk hrM]
    have hBound (z : ℝ) : k (r*z) ≤ ENNReal.ofReal C*k z := by
      unfold k
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (scaleTruncatedQuadraticPointwiseV1 r z)
    refine (lintegral_mono hBound).trans_lt ?_
    rw [lintegral_const_mul _ hk]
    exact ENNReal.mul_lt_top (by simp) hν
  · have hW : Integrable (fun z : ℝ => min 1 (z^2)) ν := by
      have hi := integrable_toReal_of_lintegral_ne_top hk.aemeasurable hν.ne
      simpa only [k,ENNReal.toReal_ofReal (le_min zero_le_one (sq_nonneg _))] using hi
    have hT : Measurable T := by
      exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        measurable_id measurable_const
    change Integrable (fun z => T (r*z)-r*T z) ν
    apply (hW.const_mul C).mono' ((hT.comp hrM).sub (hT.const_mul r)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact scaleTruncatedFirstMomentCorrectionBoundV1 r z hr
