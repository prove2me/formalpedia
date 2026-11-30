-- Prove2me | solution 1 for LinearMap.IsSymmetric.mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:43.066452+00:00
-- url     : https://prove2.me/submissions/997ecd19-7576-45e7-a699-00decd2da20e

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {x : E}
    (hzero : ∀ j : Fin n, hA.eigenvalues hn j ∉ I →
      (hA.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hA.spectralSubspace hn I := by
  let b := hA.eigenvectorBasis hn
  have hsupp : ↑(b.toBasis.repr x).support ⊆
      {j : Fin n | hA.eigenvalues hn j ∈ I} := by
    intro j hj
    by_contra hnot
    have hzero' : b.toBasis.repr x j = 0 := by
      rw [b.coe_toBasis_repr_apply]
      exact hzero j hnot
    exact (Finsupp.mem_support_iff.mp hj) hzero'
  have hxspan : x ∈ Submodule.span 𝕜
      (b '' {j : Fin n | hA.eigenvalues hn j ∈ I}) :=
    (b.toBasis.mem_span_image (s := {j : Fin n | hA.eigenvalues hn j ∈ I})).2 hsupp
  unfold spectralSubspace
  refine (Submodule.span_mono ?_) hxspan
  rintro y ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj⟩, rfl⟩
end LinearMap.IsSymmetric
