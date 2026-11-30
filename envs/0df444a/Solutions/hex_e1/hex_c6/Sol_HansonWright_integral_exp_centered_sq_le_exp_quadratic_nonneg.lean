-- Prove2me | solution 1 for HansonWright.integral_exp_centered_sq_le_exp_quadratic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:35.864903+00:00
-- url     : https://prove2.me/submissions/27b0194b-d76f-44d7-aa0a-dd64624a6542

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
import Theorems.hex_0c.hex_d4.Thm_HansonWright_integral_exp_mul_sq_le_one_add_linear_add_tail_of_hasSubgaussianMGF_of_le
import Theorems.hex_f9.hex_c6.Thm_HansonWright_exp_neg_mul_one_add_le_one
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
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_half : θ * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ ≤
      exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hm_nonneg : 0 ≤ m := by
    rw [hm_def]
    exact integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (X ω))
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_half : r ≤ 1 / 2 := by simpa [r, hr_def] using hθ_half
  have hr_lt : r < 1 := by linarith
  have hsmall : θ * C0 * exp 1 < 1 := by simpa [r, hr_def] using hr_lt
  have hbase :=
    integral_exp_mul_sq_le_one_add_linear_add_tail_of_hasSubgaussianMGF_of_le h hθ
      hC0 hc_le hsmall
  have hcenter :
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ =
        exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := by
    calc
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ
          = ∫ ω, exp (-θ * m) * exp (θ * X ω ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            rw [← exp_add]
            congr 1
            ring
      _ = exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := by
            rw [integral_const_mul]
  have htail_nonneg :
      0 ≤ exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
    have hden_pos : 0 < 1 - r := by linarith
    positivity
  have hmul_base :
      exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
        exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by
    rw [← hm_def] at hbase
    simpa [m, r, hr_def, add_assoc] using
      mul_le_mul_of_nonneg_left hbase (exp_nonneg _)
  have hmain :
      exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹))
        ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
    have hexp_le_one : exp (-θ * m) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hθ, hm_nonneg]
    have htail_mul :
        exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) ≤
          exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
      calc
        exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹))
            ≤ 1 * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by
              exact mul_le_mul_of_nonneg_right hexp_le_one htail_nonneg
        _ = exp 1 * (r ^ 2 * (1 - r)⁻¹) := by ring
    calc
      exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹))
          = exp (-(θ * m)) * (1 + θ * m) +
              exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by ring_nf
      _ ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) :=
          add_le_add (exp_neg_mul_one_add_le_one (θ * m)) htail_mul
  have htail_le :
      exp 1 * (r ^ 2 * (1 - r)⁻¹) ≤ 2 * exp 1 * r ^ 2 := by
    have hden_pos : 0 < 1 - r := by linarith
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hden_pos two_pos]
      linarith
    have hmul : r ^ 2 * (1 - r)⁻¹ ≤ r ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hinv_le (sq_nonneg r)
    calc
      exp 1 * (r ^ 2 * (1 - r)⁻¹) ≤ exp 1 * (r ^ 2 * 2) :=
        mul_le_mul_of_nonneg_left hmul (exp_pos 1).le
      _ = 2 * exp 1 * r ^ 2 := by ring
  calc
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ
        = ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ := by rw [hm_def]
    _ = exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := hcenter
    _ ≤ exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹)) := hmul_base
    _ ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) := hmain
    _ ≤ 1 + 2 * exp 1 * r ^ 2 := by linarith
    _ ≤ exp (2 * exp 1 * r ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * exp 1 * r ^ 2)
    _ = exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by rw [hr_def]
end HansonWright
