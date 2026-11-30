-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:01.027192+00:00
-- url     : https://prove2.me/submissions/15d1cfa9-0325-4609-a545-f31dd5400cde

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    {j : Fin n} (hj : hA.eigenvalues hn j ∉ I) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (hA.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  let b := hA.eigenvectorBasis hn
  change inner 𝕜 (b j) x = 0
  exact Submodule.span_induction
    (p := fun y _ => inner 𝕜 (b j) y = 0)
    (s := Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)
    (fun y hy => by
      rcases hy with ⟨i, rfl⟩
      have hne : j ≠ i := by
        intro hji
        exact hj (by simpa [hji] using i.property)
      simpa [b] using b.inner_eq_zero hne)
    (by simp)
    (fun y z _ _ hiy hiz => by simp [inner_add_right, hiy, hiz])
    (fun c y _ hiy => by rw [inner_smul_right, hiy, mul_zero])
    (by simpa [spectralSubspace] using hx)
end LinearMap.IsSymmetric
