-- Prove2me | solution 1 for HansonWright.integral_exp_inner_toEuclideanCLM_randomVector_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:44.375012+00:00
-- url     : https://prove2.me/submissions/17484e10-250b-4bd8-bb86-a211197a9cc5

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
import Theorems.hex_25.hex_19.Thm_HansonWright_inner_randomVector_hasSubgaussianMGF_of_iIndepFun
import Theorems.hex_a7.hex_49.Thm_HansonWright_integral_exp_norm_toEuclideanCLM_randomVector_sq_le
import Theorems.hex_eb.hex_27.Thm_HansonWright_integrable_exp_norm_toEuclideanCLM_randomVector_sq
import Theorems.hex_c7.hex_29.Thm_HansonWright_integrable_exp_inner_toEuclideanCLM_randomVector_prod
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
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ p : Ω × Ω,
        exp (l * inner ℝ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X p.1))
          (randomVector X p.2)) ∂(μ.prod μ) ≤
      exp (exp 1 ^ 2 * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let θ : ℝ := K ^ 2 * l ^ 2 / 2
  let f : Ω × Ω → ℝ :=
    fun p => exp (l * inner ℝ (T (randomVector X p.1)) (randomVector X p.2))
  have hf_int : Integrable f (μ.prod μ) :=
    integrable_exp_inner_toEuclideanCLM_randomVector_prod A h_indep hX_subG (by
      exact lt_of_le_of_lt hsmall (by norm_num))
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hsquare_bound :
      ∫ ω,
          exp (θ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2) ∂μ ≤
        exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) :=
    integral_exp_norm_toEuclideanCLM_randomVector_sq_le A hθ_nonneg
      h_indep hX_subG (by simpa [θ, T] using hsmall)
  have hsquare_int :
      Integrable (fun ω =>
        exp (θ * ‖T (randomVector X ω)‖ ^ 2)) μ := by
    simpa [T] using
      integrable_exp_norm_toEuclideanCLM_randomVector_sq
        (μ := μ) (A := A) (X := X) (K := K) (θ := θ)
        hθ_nonneg h_indep hX_subG (lt_of_le_of_lt (by simpa [θ, T] using hsmall) (by norm_num))
  have hinner_bound :
      (fun ω₁ => ∫ ω₂, f (ω₁, ω₂) ∂μ) ≤ᵐ[μ]
        fun ω₁ => exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) := by
    filter_upwards with ω₁
    have hlin :=
      inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG
        (T (randomVector X ω₁))
    have hmgf := hlin.mgf_le l
    calc
      ∫ ω₂, f (ω₁, ω₂) ∂μ
          = mgf (fun ω₂ => inner ℝ (T (randomVector X ω₁)) (randomVector X ω₂)) μ l := by
            rfl
      _ ≤ exp ((K ^ 2 * ‖T (randomVector X ω₁)‖ ^ 2) * l ^ 2 / 2) := hmgf
      _ = exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) := by
            congr 1
            dsimp [θ]
            ring
  calc
    ∫ p : Ω × Ω, f p ∂(μ.prod μ)
        = ∫ ω₁, ∫ ω₂, f (ω₁, ω₂) ∂μ ∂μ := by
            rw [integral_prod f hf_int]
    _ ≤ ∫ ω₁, exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) ∂μ := by
            exact integral_mono_ae hf_int.integral_prod_left
              hsquare_int
              hinner_bound
    _ ≤ exp (2 * exp 1 ^ 2 * θ * K ^ 2 * frobeniusNorm A ^ 2) := by
            simpa [T] using hsquare_bound
    _ = exp (exp 1 ^ 2 * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2) := by
            congr 1
            dsimp [θ]
            ring
end HansonWright
