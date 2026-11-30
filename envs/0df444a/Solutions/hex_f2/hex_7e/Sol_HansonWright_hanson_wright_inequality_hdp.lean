-- Prove2me | solution 1 for HansonWright.hanson_wright_inequality_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:45.247153+00:00
-- url     : https://prove2.me/submissions/cda3a7f1-ba67-471e-8358-28930d7874a3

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
import Theorems.hex_cb.hex_40.Thm_HansonWright_hanson_wright_inequality_hdp_explicit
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
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K : ℝ} (hK_def : K = maxSubGaussianPsi2Norm X μ) (hK : 0 < K)
    (h_indep : iIndepFun X μ)
    (hX_center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_finite : ∀ i, HasFiniteSubGaussianPsi2Norm (X i) μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤
        2 * exp (-c *
          min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
            (t / (K ^ 2 * operatorNorm A))) := by
  let C0 : ℝ := 64 * exp 1 ^ 2
  have hexp_pos : 0 < exp 1 := exp_pos 1
  have hexp_ge_one : 1 ≤ exp 1 := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hexp_le_eight : exp 1 ≤ 8 := by
    nlinarith [exp_one_lt_three.le]
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    positivity
  have hC0_domain : 4 * exp 1 ≤ C0 := by
    dsimp [C0]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
      (by positivity : 0 ≤ 4 * exp 1)
    nlinarith
  have hC0_diag_quad : 8 * exp 1 ^ 3 ≤ C0 := by
    dsimp [C0]
    have hmul := mul_le_mul_of_nonneg_left hexp_le_eight
      (by positivity : 0 ≤ 8 * exp 1 ^ 2)
    nlinarith
  have hC0_ge_offdiag : 16 * exp 1 ≤ C0 := by
    dsimp [C0]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
      (by positivity : 0 ≤ 16 * exp 1)
    nlinarith
  have hC0_ge_one : 1 ≤ C0 := by
    dsimp [C0]
    nlinarith [hexp_ge_one, sq_nonneg (exp 1)]
  have hC0_sq_ge : C0 ≤ C0 ^ 2 := by
    have hC0_nonneg : 0 ≤ C0 := hC0_pos.le
    have hmul := mul_le_mul hC0_ge_one (le_refl C0) hC0_nonneg hC0_nonneg
    simpa [pow_two] using hmul
  have hC0_offdiag_domain : 16 * exp 1 ≤ C0 ^ 2 :=
    hC0_ge_offdiag.trans hC0_sq_ge
  have hC0_offdiag_quad : 64 * exp 1 ^ 2 ≤ C0 := by
    dsimp [C0]
    rfl
  refine ⟨1 / (4 * C0), by positivity, ?_⟩
  intro t ht
  by_cases hF : 0 < frobeniusNorm A
  · by_cases hOp : 0 < operatorNorm A
    · simpa [one_div] using
        hanson_wright_inequality_hdp_explicit (μ := μ) (A := A) (X := X)
          (K := K) (C := C0) (t := t) hK_def hK hC0_pos hC0_domain
          hC0_diag_quad hC0_offdiag_domain hC0_offdiag_quad hF hOp
          h_indep hX_center hX_finite ht
    · have hOp_nonneg : 0 ≤ operatorNorm A := by
        unfold operatorNorm
        exact norm_nonneg _
      have hOp_zero : operatorNorm A = 0 := le_antisymm (le_of_not_gt hOp) hOp_nonneg
      have hfirst_nonneg :
          0 ≤ t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2) := by positivity
      have hsecond_zero : t / (K ^ 2 * operatorNorm A) = 0 := by
        rw [hOp_zero, mul_zero, div_zero]
      have hmin :
          min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
              (t / (K ^ 2 * operatorNorm A)) = 0 := by
        rw [hsecond_zero, min_eq_right hfirst_nonneg]
      calc
        (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤ (1 : ℝ) :=
          ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        _ ≤ 2 * exp (-(1 / (4 * C0)) *
            min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
              (t / (K ^ 2 * operatorNorm A))) := by
            rw [hmin]
            norm_num
  · have hF_nonneg : 0 ≤ frobeniusNorm A := by
      unfold frobeniusNorm
      exact sqrt_nonneg _
    have hF_zero : frobeniusNorm A = 0 := le_antisymm (le_of_not_gt hF) hF_nonneg
    have hOp_nonneg : 0 ≤ operatorNorm A := by
      unfold operatorNorm
      exact norm_nonneg _
    have hfirst_zero :
        t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2) = 0 := by
      rw [hF_zero]
      simp
    have hsecond_nonneg : 0 ≤ t / (K ^ 2 * operatorNorm A) :=
      div_nonneg ht (mul_nonneg (sq_nonneg K) hOp_nonneg)
    have hmin :
        min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
            (t / (K ^ 2 * operatorNorm A)) = 0 := by
      rw [hfirst_zero, min_eq_left hsecond_nonneg]
    calc
      (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤ (1 : ℝ) :=
        ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      _ ≤ 2 * exp (-(1 / (4 * C0)) *
          min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
            (t / (K ^ 2 * operatorNorm A))) := by
          rw [hmin]
          norm_num
end HansonWright
