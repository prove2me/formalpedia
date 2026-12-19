-- Prove2me | solution 1 for CVQKD.exists_sqrt_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:13.643965+00:00
-- url     : https://prove2.me/submissions/6617f8ef-445c-4e32-99d3-d800d13d0e0c

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section

section
/-! A finite-dimensional contractive factor constructed from Mathlib's
`LinearMap.compLeftInverse` and orthogonal projection onto the range.
The factorisation makes no invertibility or commutativity assumption. -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD

private theorem exists_contraction_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (f g : E →ₗ[ℂ] E)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    ∃ L : E →L[ℂ] E, (∀ x, ‖L x‖ ≤ ‖x‖) ∧ ∀ x, L (g x) = f x := by
  let K := LinearMap.range g
  let F := f.compLeftInverse g
  have hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖g x‖ := ⟨1, by simpa using h⟩
  have hF : ∀ y : K, ‖F y‖ ≤ ‖y‖ := by
    rintro ⟨y, x, rfl⟩
    change ‖F ⟨g x, LinearMap.mem_range_self g x⟩‖ ≤ ‖g x‖
    rw [LinearMap.compLeftInverse_apply_of_bdd f g hb x (g x) rfl]
    exact h x
  refine ⟨F.comp K.orthogonalProjectionOnto, ?_, ?_⟩
  · intro x
    exact (hF _).trans (K.norm_orthogonalProjectionOnto_apply_le x)
  · intro x
    change F (K.orthogonalProjectionOnto (g x)) = f x
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨g x, LinearMap.mem_range_self g x⟩]
    exact LinearMap.compLeftInverse_apply_of_bdd f g hb x (g x) rfl

private theorem norm_sq_matrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) M x‖ ^ 2 =
      (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) (star M * M) x)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [map_mul, map_star]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_right ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) M) x
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) M x)).symm
end CVQKD
end

/-! A finite-dimensional contractive factor constructed from Mathlib's
`LinearMap.compLeftInverse` and orthogonal projection onto the range.
The factorisation makes no invertibility or commutativity assumption. -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD

theorem solution {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ L : Matrix n n ℂ, star L * L ≤ 1 ∧ L * CFC.sqrt S = CFC.sqrt A := by
  have hS : 0 ≤ S := hA.trans hAS
  let f := ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) (CFC.sqrt A)).toLinearMap
  let g := ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) (CFC.sqrt S)).toLinearMap
  have hn : ∀ x, ‖f x‖ ≤ ‖g x‖ := by
    intro x
    have hp := (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hAS)).re_inner_nonneg_right x
    have heA : ‖f x‖ ^ 2 = (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) A x)).re := by
      dsimp [f]
      rw [norm_sq_matrix_apply, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self A hA]
    have heS : ‖g x‖ ^ 2 = (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) S x)).re := by
      dsimp [g]
      rw [norm_sq_matrix_apply, (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self S hS]
    change 0 ≤ (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) (S - A) x)).re at hp
    simp only [map_sub, sub_apply, inner_sub_right, Complex.sub_re] at hp
    nlinarith [norm_nonneg (f x), norm_nonneg (g x)]
  obtain ⟨T, hT, hcomp⟩ := exists_contraction_of_norm_le f g hn
  let L := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).symm T
  have hnL : ‖L‖ ≤ 1 := by
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) L‖ ≤ 1
    rw [StarAlgEquiv.apply_symm_apply]
    exact T.opNorm_le_bound zero_le_one (by simpa using hT)
  refine ⟨L, ?_, ?_⟩
  · apply (CStarAlgebra.norm_le_one_iff_of_nonneg (star L * L)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg L]
  · apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).injective
    rw [map_mul]
    apply ContinuousLinearMap.ext
    intro x
    change ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)) L) (g x) = f x
    simpa only [L, StarAlgEquiv.apply_symm_apply] using hcomp x
