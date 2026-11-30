-- Prove2me | solution 1 for HansonWright.integrable_exp_quadraticForm_cutMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:05.893233+00:00
-- url     : https://prove2.me/submissions/c43dfd92-4412-4945-83df-92dba1be2a7f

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
import Theorems.hex_1c.hex_c6.Thm_HansonWright_measure_map_prod_map_of_aemeasurable
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_fe.hex_fd.Thm_HansonWright_coordinateMask_aemeasurable
import Theorems.hex_33.hex_c4.Thm_HansonWright_coordinateMask_indepFun_compl
import Theorems.hex_2c.hex_10.Thm_HansonWright_inner_toEuclideanCLM_cutMatrix_eq_inner_masks
import Theorems.hex_8b.hex_9f.Thm_HansonWright_quadraticForm_eq_inner_toEuclideanCLM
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
    (s : Finset (Fin n)) {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall :
      (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm (cutMatrix A s) ^ 2 * exp 1 < 1) :
    Integrable
      (fun ω => exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω))) μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Ω → E :=
    fun ω => coordinateMask ((Finset.univ : Finset (Fin n)) \ s) (randomVector X ω)
  let V : Ω → E := fun ω => coordinateMask s (randomVector X ω)
  let ψ : Ω → E × E := fun ω => (U ω, V ω)
  let g : E × E → ℝ :=
    fun p => exp (l * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1) p.2)
  let F : Ω × Ω → ℝ :=
    fun p => exp (l * inner ℝ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cutMatrix A s) (randomVector X p.1))
      (randomVector X p.2))
  let H : Ω → ℝ :=
    fun ω => exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω))
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hX_subG i).aemeasurable
  have hprod_int : Integrable F (μ.prod μ) := by
    dsimp [F]
    exact integrable_exp_inner_toEuclideanCLM_randomVector_prod (cutMatrix A s)
      h_indep hX_subG hsmall
  have hU_meas : AEMeasurable U μ := by
    dsimp [U]
    exact coordinateMask_aemeasurable _ hX_meas
  have hV_meas : AEMeasurable V μ := by
    dsimp [V]
    exact coordinateMask_aemeasurable _ hX_meas
  have hψ_meas : AEMeasurable ψ μ := hU_meas.prodMk hV_meas
  let φ : Ω × Ω → E × E := fun p => (U p.1, V p.2)
  have hφ_meas : AEMeasurable φ (μ.prod μ) :=
    (AEMeasurable.comp_fst (μ := μ) (ν := μ) hU_meas).prodMk
      (AEMeasurable.comp_snd (μ := μ) (ν := μ) hV_meas)
  have hUV_indep : U ⟂ᵢ[μ] V := by
    dsimp [U, V]
    exact coordinateMask_indepFun_compl h_indep hX_meas s
  have hmap_same : μ.map ψ = (μ.map U).prod (μ.map V) := by
    simpa [ψ] using hUV_indep.map_prod_eq_prod_map_map hU_meas hV_meas
  have hmap_prod : (μ.map U).prod (μ.map V) = (μ.prod μ).map φ := by
    simpa [φ] using measure_map_prod_map_of_aemeasurable (μ := μ) (ν := μ) hU_meas hV_meas
  have hg_aesm : AEStronglyMeasurable g ((μ.map U).prod (μ.map V)) := by
    dsimp [g]
    fun_prop
  have hg_aesm_prod : AEStronglyMeasurable g ((μ.prod μ).map φ) := by
    rwa [← hmap_prod]
  have hF_eq : F = g ∘ φ := by
    ext p
    dsimp [F, g, φ, U, V]
    rw [inner_toEuclideanCLM_cutMatrix_eq_inner_masks]
  have hcomp_int : Integrable (g ∘ φ) (μ.prod μ) := by
    rw [← hF_eq]
    exact hprod_int
  have hg_int_prod : Integrable g ((μ.prod μ).map φ) :=
    (integrable_map_measure hg_aesm_prod hφ_meas).2 hcomp_int
  have hg_int_same : Integrable g (μ.map ψ) := by
    rw [hmap_same, hmap_prod]
    exact hg_int_prod
  have hH_eq : H = g ∘ ψ := by
    ext ω
    dsimp [H, g, ψ, U, V]
    have hq :=
      quadraticForm_eq_inner_toEuclideanCLM (cutMatrix A s) (fun i => X i ω)
    rw [hq]
    rw [inner_toEuclideanCLM_cutMatrix_eq_inner_masks]
    rfl
  have hcomp_same : Integrable (g ∘ ψ) μ :=
    (integrable_map_measure (by
      rw [hmap_same]
      exact hg_aesm) hψ_meas).1 hg_int_same
  change Integrable H μ
  rw [hH_eq]
  exact hcomp_same
end HansonWright
