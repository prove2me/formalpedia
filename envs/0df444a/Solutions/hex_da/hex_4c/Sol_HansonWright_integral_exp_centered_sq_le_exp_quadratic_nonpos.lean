-- Prove2me | solution 1 for HansonWright.integral_exp_centered_sq_le_exp_quadratic_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:37.928167+00:00
-- url     : https://prove2.me/submissions/148f5976-af63-4737-b1d2-6ddf3f51f4e9

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_3f.hex_4a.Thm_HansonWright_integral_fourth_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_1a.hex_d3.Thm_HansonWright_exp_neg_le_one_sub_add_sq
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : θ ≤ 0)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) :
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ ≤
      exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
  set a : ℝ := -θ with ha_def
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  set M4 : ℝ := ∫ ω, X ω ^ 4 ∂μ with hM4_def
  have ha_nonneg : 0 ≤ a := by rw [ha_def]; linarith
  have hX2_int : Integrable (fun ω => X ω ^ 2) μ := by
    exact integrable_pow_of_integrable_exp_mul
      (X := X) (t := 1) one_ne_zero
      (by simpa using h.integrable_exp_mul 1)
      (by simpa using h.integrable_exp_mul (-1)) 2
  have hX4_int : Integrable (fun ω => X ω ^ 4) μ := by
    exact integrable_pow_of_integrable_exp_mul
      (X := X) (t := 1) one_ne_zero
      (by simpa using h.integrable_exp_mul 1)
      (by simpa using h.integrable_exp_mul (-1)) 4
  have hneg_int : Integrable (fun ω => exp (-a * X ω ^ 2)) μ := by
    exact Integrable.of_bound
      ((hX2_int.aemeasurable.const_mul (-a)).exp.aestronglyMeasurable) 1 (by
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_nonneg) (sq_nonneg (X ω)))
  have hpoly_int :
      Integrable (fun ω => 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4) μ :=
    ((integrable_const 1).sub (hX2_int.const_mul a)).add (hX4_int.const_mul (a ^ 2))
  have hneg_bound :
      ∫ ω, exp (-a * X ω ^ 2) ∂μ ≤ 1 - a * m + a ^ 2 * M4 := by
    have hpoint :
        (fun ω => exp (-a * X ω ^ 2)) ≤ᵐ[μ]
          fun ω => 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 := by
      filter_upwards with ω
      have hbasic := exp_neg_le_one_sub_add_sq
        (mul_nonneg ha_nonneg (sq_nonneg (X ω)))
      calc
        exp (-a * X ω ^ 2) = exp (-(a * X ω ^ 2)) := by ring_nf
        _ ≤ 1 - (a * X ω ^ 2) + (a * X ω ^ 2) ^ 2 := hbasic
        _ = 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 := by ring_nf
    calc
      ∫ ω, exp (-a * X ω ^ 2) ∂μ
          ≤ ∫ ω, 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 ∂μ :=
            integral_mono_ae hneg_int hpoly_int hpoint
      _ = 1 - a * m + a ^ 2 * M4 := by
        calc
          ∫ ω, 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 ∂μ
              = ∫ ω, (1 - a * X ω ^ 2) + a ^ 2 * X ω ^ 4 ∂μ := by rfl
          _ = ∫ ω, 1 - a * X ω ^ 2 ∂μ + ∫ ω, a ^ 2 * X ω ^ 4 ∂μ := by
              rw [show (fun ω => (1 - a * X ω ^ 2) + a ^ 2 * X ω ^ 4) =
                (fun ω => 1 - a * X ω ^ 2) + (fun ω => a ^ 2 * X ω ^ 4) by
                rfl]
              exact integral_add ((integrable_const 1).sub (hX2_int.const_mul a))
                (hX4_int.const_mul (a ^ 2))
          _ = (1 - a * m) + a ^ 2 * M4 := by
              rw [integral_sub (integrable_const 1) (hX2_int.const_mul a)]
              rw [integral_const_mul, integral_const_mul]
              simp [hm_def, hM4_def]
          _ = 1 - a * m + a ^ 2 * M4 := by ring_nf
  have hcenter :
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ =
        exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := by
    calc
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ
          = ∫ ω, exp (a * m) * exp (-a * X ω ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            rw [← exp_add]
            congr 1
            rw [ha_def]
            ring_nf
      _ = exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := by
            rw [integral_const_mul]
  have hM4_bound : M4 ≤ 2 * exp 1 * (C0 * exp 1) ^ 2 := by
    rw [hM4_def]
    exact integral_fourth_le_of_hasSubgaussianMGF_of_le h hC0 hc_le
  have hmgf_le_exp_M4 :
      exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ ≤ exp (a ^ 2 * M4) := by
    calc
      exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ
          ≤ exp (a * m) * (1 - a * m + a ^ 2 * M4) := by
            exact mul_le_mul_of_nonneg_left hneg_bound (exp_nonneg _)
      _ ≤ exp (a * m) * exp (-a * m + a ^ 2 * M4) := by
            exact mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (-a * m + a ^ 2 * M4)])
              (exp_nonneg _)
      _ = exp (a ^ 2 * M4) := by
            rw [← exp_add]
            ring_nf
  have hquad_le :
      a ^ 2 * M4 ≤ a ^ 2 * (2 * exp 1 * (C0 * exp 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hM4_bound (sq_nonneg a)
  calc
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ
        = ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ := by rw [hm_def]
    _ = exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := hcenter
    _ ≤ exp (a ^ 2 * M4) := hmgf_le_exp_M4
    _ ≤ exp (a ^ 2 * (2 * exp 1 * (C0 * exp 1) ^ 2)) :=
        exp_le_exp.mpr hquad_le
    _ = exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
        rw [ha_def]
        ring_nf
end HansonWright
