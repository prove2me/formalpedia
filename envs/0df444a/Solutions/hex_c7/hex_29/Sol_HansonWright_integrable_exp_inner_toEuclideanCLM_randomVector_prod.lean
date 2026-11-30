-- Prove2me | solution 1 for HansonWright.integrable_exp_inner_toEuclideanCLM_randomVector_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:05:29.747873+00:00
-- url     : https://prove2.me/submissions/b6431b65-f574-4a8d-9994-4caa4be64b22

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
import Theorems.hex_5f.hex_7d.Thm_HansonWright_randomVector_aemeasurable
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_25.hex_19.Thm_HansonWright_inner_randomVector_hasSubgaussianMGF_of_iIndepFun
import Theorems.hex_eb.hex_27.Thm_HansonWright_integrable_exp_norm_toEuclideanCLM_randomVector_sq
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
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable
      (fun p : Ω × Ω =>
        exp (l * inner ℝ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X p.1))
          (randomVector X p.2))) (μ.prod μ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let θ : ℝ := K ^ 2 * l ^ 2 / 2
  let f : Ω × Ω → ℝ :=
    fun p => exp (l * inner ℝ (T (randomVector X p.1)) (randomVector X p.2))
  have hX_aemeas : AEMeasurable (randomVector X) μ :=
    randomVector_aemeasurable fun i => (hX_subG i).aemeasurable
  have hf_aesm : AEStronglyMeasurable f (μ.prod μ) := by
    have hleft :
        AEMeasurable (fun p : Ω × Ω => T (randomVector X p.1)) (μ.prod μ) :=
      T.continuous.aemeasurable.comp_aemeasurable
        (AEMeasurable.comp_fst (μ := μ) (ν := μ) hX_aemeas)
    have hright :
        AEMeasurable (fun p : Ω × Ω => randomVector X p.2) (μ.prod μ) :=
      AEMeasurable.comp_snd (μ := μ) (ν := μ) hX_aemeas
    have hinner :
        AEMeasurable
          (fun p : Ω × Ω => inner ℝ (T (randomVector X p.1)) (randomVector X p.2))
          (μ.prod μ) :=
      AEMeasurable.inner hleft hright
    exact ((hinner.const_mul l).exp).aestronglyMeasurable
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hsquare_int :
      Integrable (fun ω =>
        exp (θ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2)) μ :=
    integrable_exp_norm_toEuclideanCLM_randomVector_sq A hθ_nonneg
      h_indep hX_subG (by simpa [θ, T] using hsmall)
  rw [integrable_prod_iff hf_aesm]
  constructor
  · filter_upwards with ω₁
    exact
      (inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG
        (T (randomVector X ω₁))).integrable_exp_mul l
  · have hinner_norm_bound :
        (fun ω₁ => ∫ ω₂, ‖f (ω₁, ω₂)‖ ∂μ) ≤ᵐ[μ]
          fun ω₁ => exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) := by
      filter_upwards with ω₁
      have hnorm_eq :
          ∫ ω₂, ‖f (ω₁, ω₂)‖ ∂μ = ∫ ω₂, f (ω₁, ω₂) ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω₂
        dsimp [f]
        rw [abs_of_nonneg (exp_nonneg _)]
      have hlin :=
        inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG
          (T (randomVector X ω₁))
      have hmgf := hlin.mgf_le l
      rw [hnorm_eq]
      calc
        ∫ ω₂, f (ω₁, ω₂) ∂μ
            = mgf (fun ω₂ => inner ℝ (T (randomVector X ω₁)) (randomVector X ω₂)) μ l := by
              rfl
        _ ≤ exp ((K ^ 2 * ‖T (randomVector X ω₁)‖ ^ 2) * l ^ 2 / 2) := hmgf
        _ = exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) := by
              congr 1
              dsimp [θ]
              ring
    have houter_bound :
        (fun ω₁ => ‖∫ ω₂, ‖f (ω₁, ω₂)‖ ∂μ‖) ≤ᵐ[μ]
          fun ω₁ => exp (θ * ‖T (randomVector X ω₁)‖ ^ 2) := by
      filter_upwards [hinner_norm_bound] with ω₁ hω₁
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hω₁
      · exact integral_nonneg fun ω₂ => norm_nonneg _
    exact Integrable.mono' (by simpa [θ, T] using hsquare_int)
      hf_aesm.norm.integral_prod_right' houter_bound
end HansonWright
