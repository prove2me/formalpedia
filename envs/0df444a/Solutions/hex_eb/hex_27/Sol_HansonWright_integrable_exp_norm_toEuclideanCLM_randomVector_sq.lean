-- Prove2me | solution 1 for HansonWright.integrable_exp_norm_toEuclideanCLM_randomVector_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:52.037956+00:00
-- url     : https://prove2.me/submissions/fe05efd0-c734-4197-87a5-6a74fce769ae

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_16.hex_97.Thm_HansonWright_integral_exp_innerSL_stdGaussian
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_5f.hex_7d.Thm_HansonWright_randomVector_aemeasurable
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_22.hex_ef.Thm_HansonWright_eigenvalue_adjoint_comp_le_opNorm_sq
import Theorems.hex_f5.hex_ee.Thm_HansonWright_integrable_exp_quadratic_stdGaussian
import Theorems.hex_25.hex_19.Thm_HansonWright_inner_randomVector_hasSubgaussianMGF_of_iIndepFun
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
    {X : Fin n → Ω → ℝ} {K θ : ℝ} (hθ : 0 ≤ θ)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall : θ * K ^ 2 * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable (fun ω =>
      exp (θ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (randomVector X ω)‖ ^ 2)) μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let U : E →L[ℝ] E := ContinuousLinearMap.adjoint T
  let S : E →L[ℝ] E := ContinuousLinearMap.adjoint U ∘L U
  let hSpos : S.toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self U).toLinearMap
  let s : ℝ := sqrt (2 * θ)
  let f : E × Ω → ℝ := fun p => exp (s * inner ℝ (U p.1) (randomVector X p.2))
  have hs_sq : s ^ 2 = 2 * θ := by
    dsimp [s]
    rw [sq_sqrt]
    nlinarith
  have hKθ_nonneg : 0 ≤ K ^ 2 * θ := mul_nonneg (sq_nonneg K) hθ
  have hUnorm : ‖U‖ = operatorNorm A := by
    dsimp [U, T, operatorNorm]
    exact ContinuousLinearMap.adjoint.norm_map _
  have hsmall_eig_lt :
      ∀ i : Fin (Module.finrank ℝ E),
        (K ^ 2 * θ) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 < 1 := by
    intro i
    have heig_le : hSpos.isSymmetric.eigenvalues rfl i ≤ ‖U‖ ^ 2 := by
      simpa [S, hSpos] using eigenvalue_adjoint_comp_le_opNorm_sq U i
    have hstep :
        (K ^ 2 * θ) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤
          (K ^ 2 * θ) * ‖U‖ ^ 2 * exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heig_le hKθ_nonneg) (exp_nonneg 1)
    exact lt_of_le_of_lt hstep (by
      rw [hUnorm]
      nlinarith [hsmall])
  have hquad_int :
      Integrable (fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g)) γ :=
    integrable_exp_quadratic_stdGaussian S hSpos hKθ_nonneg hsmall_eig_lt
  have hf_aesm : AEStronglyMeasurable f (γ.prod μ) := by
    have hX_aemeas : AEMeasurable (randomVector X) μ :=
      randomVector_aemeasurable fun i => (hX_subG i).aemeasurable
    have hU_aemeas :
        AEMeasurable (fun p : E × Ω => U p.1) (γ.prod μ) :=
      AEMeasurable.comp_fst (μ := γ) (ν := μ) U.continuous.aemeasurable
    have hX_prod :
        AEMeasurable (fun p : E × Ω => randomVector X p.2) (γ.prod μ) :=
      AEMeasurable.comp_snd (μ := γ) (ν := μ) hX_aemeas
    have hinner :
        AEMeasurable
          (fun p : E × Ω => inner ℝ (U p.1) (randomVector X p.2)) (γ.prod μ) := by
      exact AEMeasurable.inner hU_aemeas hX_prod
    exact ((hinner.const_mul s).exp).aestronglyMeasurable
  have hinner_bound : (fun g : E => ∫ ω, f (g, ω) ∂μ) ≤ᵐ[γ]
      fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
    filter_upwards with g
    have hlin := inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG (U g)
    have hmgf := hlin.mgf_le s
    have hnorm_sq : ‖U g‖ ^ 2 = inner ℝ (S g) g := by
      simpa [S] using ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left U g
    calc
      ∫ ω, f (g, ω) ∂μ
          = mgf (fun ω => inner ℝ (U g) (randomVector X ω)) μ s := by
            rfl
      _ ≤ exp ((K ^ 2 * ‖U g‖ ^ 2) * s ^ 2 / 2) := hmgf
      _ = exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
            rw [hs_sq, hnorm_sq]
            congr 1
            ring
  have hnorm_inner_bound : (fun g : E => ∫ ω, ‖f (g, ω)‖ ∂μ) ≤ᵐ[γ]
      fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
    filter_upwards [hinner_bound] with g hg
    have hnorm_eq : ∫ ω, ‖f (g, ω)‖ ∂μ = ∫ ω, f (g, ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [f]
      rw [abs_of_nonneg (exp_nonneg _)]
    rwa [hnorm_eq]
  have hf_int : Integrable f (γ.prod μ) := by
    rw [integrable_prod_iff hf_aesm]
    constructor
    · filter_upwards with g
      exact
        (inner_randomVector_hasSubgaussianMGF_of_iIndepFun h_indep hX_subG (U g)).integrable_exp_mul s
    · have hnorm_outer_bound :
          (fun g : E => ‖∫ ω, ‖f (g, ω)‖ ∂μ‖) ≤ᵐ[γ]
            fun g : E => exp ((K ^ 2 * θ) * inner ℝ (S g) g) := by
        filter_upwards [hnorm_inner_bound] with g hg
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact hg
        · exact integral_nonneg fun ω => norm_nonneg _
      exact Integrable.mono' hquad_int hf_aesm.norm.integral_prod_right' hnorm_outer_bound
  have hleft_eq :
      (fun ω => exp (θ * ‖T (randomVector X ω)‖ ^ 2)) =
        fun ω => ∫ g : E, f (g, ω) ∂γ := by
    ext ω
    have hfg : (fun g : E => f (g, ω)) =
        fun g : E => exp (s * inner ℝ (T (randomVector X ω)) g) := by
      ext g
      dsimp [f, U]
      rw [ContinuousLinearMap.adjoint_inner_left T (randomVector X ω) g]
      rw [real_inner_comm]
    rw [hfg, integral_exp_innerSL_stdGaussian (E := E) (T (randomVector X ω)) s]
    rw [hs_sq]
    congr 1
    ring
  have hprod_inner_int :
      Integrable (fun ω => ∫ g : E, f (g, ω) ∂γ) μ :=
    (hf_int.swap).integral_prod_left
  simpa [T, hleft_eq] using hprod_inner_int
end HansonWright
