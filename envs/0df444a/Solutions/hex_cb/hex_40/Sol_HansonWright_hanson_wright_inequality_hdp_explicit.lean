-- Prove2me | solution 1 for HansonWright.hanson_wright_inequality_hdp_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:16.826051+00:00
-- url     : https://prove2.me/submissions/f95a44e3-1f24-412b-80cf-6e32e71e723d

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_7b.hex_56.Thm_HansonWright_hanson_wright_inequality
import Theorems.hex_60.hex_c1.Thm_hasSubgaussianMGF_of_subGaussianPsi2Norm_le
import Theorems.hex_0e.hex_5b.Thm_subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C t : ℝ} (hK_def : K = maxSubGaussianPsi2Norm X μ) (hK : 0 < K)
    (hC : 0 < C) (hC_domain : 4 * exp 1 ≤ C)
    (hC_diag_quad : 8 * exp 1 ^ 3 ≤ C)
    (hC_offdiag_domain : 16 * exp 1 ≤ C ^ 2)
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C)
    (hF : 0 < frobeniusNorm A) (hOp : 0 < operatorNorm A)
    (h_indep : iIndepFun X μ)
    (hX_center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_finite : ∀ i, HasFiniteSubGaussianPsi2Norm (X i) μ)
    (ht : 0 ≤ t) :
    (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤
      2 * exp (-(1 / (4 * C)) *
        min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
          (t / (K ^ 2 * operatorNorm A))) := by
  have hX_center_used : ∀ i, ∫ ω, X i ω ∂μ = 0 := hX_center
  have hX_subG_K :
      ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ := by
    intro i
    have hnorm_le : subGaussianPsi2Norm (X i) μ ≤ K := by
      rw [hK_def]
      exact subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm (X := X) (μ := μ) i
    exact hasSubgaussianMGF_of_subGaussianPsi2Norm_le (hX_finite i) hnorm_le
  exact
    hanson_wright_inequality (μ := μ) (A := A) (X := X) (K := K) (C := C)
      (t := t) hK hC hC_domain hC_diag_quad hC_offdiag_domain
      hC_offdiag_quad hF hOp h_indep hX_subG_K ht
end HansonWright
