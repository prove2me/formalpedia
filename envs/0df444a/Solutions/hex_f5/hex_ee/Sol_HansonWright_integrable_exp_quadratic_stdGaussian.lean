-- Prove2me | solution 1 for HansonWright.integrable_exp_quadratic_stdGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:11.804085+00:00
-- url     : https://prove2.me/submissions/f9d61779-8bb1-48a7-9acf-be28a753e8b2

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_f8.hex_10.Thm_HansonWright_hasSubgaussianMGF_id_gaussianReal_zero_one
import Theorems.hex_09.hex_21.Thm_HansonWright_symmetric_inner_apply_eq_sum_eigenvalues_repr
import Theorems.hex_26.hex_3e.Thm_HansonWright_orthonormalBasis_repr_sum_smul
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_21.hex_5c.Thm_HansonWright_integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →L[ℝ] E) (hTpos : T.toLinearMap.IsPositive) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsmall : ∀ i : Fin (Module.finrank ℝ E),
      θ * hTpos.isSymmetric.eigenvalues rfl i * exp 1 < 1) :
    Integrable (fun x : E => exp (θ * inner ℝ (T x) x)) (stdGaussian E) := by
  let hsym := hTpos.isSymmetric
  let b := hsym.eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let lam : Fin (Module.finrank ℝ E) → ℝ := fun i => hsym.eigenvalues rfl i
  have hnonneg : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ lam i := by
    intro i
    simpa [lam, hsym] using hTpos.nonneg_eigenvalues
      (by rfl : Module.finrank ℝ E = Module.finrank ℝ E) i
  have hsynth_aemeas :
      AEMeasurable (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
        (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) := by
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const).aemeasurable
  have hf_aesm :
      AEStronglyMeasurable (fun x : E => exp (θ * inner ℝ (T x) x))
        (Measure.map (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
          (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)) := by
    fun_prop
  have hpoint : ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      exp (θ * inner ℝ (T (∑ i, z i • b i)) (∑ i, z i • b i)) =
        ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2) := by
    intro z
    change exp (θ * inner ℝ (T.toLinearMap (∑ i, z i • b i)) (∑ i, z i • b i)) =
      ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2)
    have hquad :=
      symmetric_inner_apply_eq_sum_eigenvalues_repr T.toLinearMap hsym (∑ i, z i • b i)
    rw [hquad]
    have hsum_eq :
        (∑ i : Fin (Module.finrank ℝ E),
            hsym.eigenvalues rfl i * (hsym.eigenvectorBasis rfl).repr
              (∑ i, z i • b i) i ^ 2) =
          ∑ i : Fin (Module.finrank ℝ E), lam i * z i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hcoord :
          (hsym.eigenvectorBasis rfl).repr (∑ i, z i • b i) i = z i := by
        change b.repr (∑ i, z i • b i) i = z i
        exact orthonormalBasis_repr_sum_smul b z i
      rw [hcoord]
    rw [hsum_eq]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [integrable_map_measure hf_aesm hsynth_aemeas]
  refine (MeasureTheory.Integrable.fintype_prod (𝕜 := ℝ)
    (ι := Fin (Module.finrank ℝ E)) (E := ℝ)
    (f := fun i x => exp ((θ * lam i) * x ^ 2))
    (μ := fun _ => gaussianReal 0 1) ?_).congr ?_
  · intro i
    have hθi : 0 ≤ θ * lam i := mul_nonneg hθ (hnonneg i)
    exact integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le
      (μ := gaussianReal 0 1) hasSubgaussianMGF_id_gaussianReal_zero_one
      (θ := θ * lam i) (C0 := 1) hθi (by norm_num) (by norm_num) (by
        simpa [mul_assoc] using hsmall i)
  · filter_upwards with z
    exact (hpoint z).symm
end HansonWright
