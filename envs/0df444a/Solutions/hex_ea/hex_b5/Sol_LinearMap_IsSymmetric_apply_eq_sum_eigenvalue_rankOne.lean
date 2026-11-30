-- Prove2me | solution 1 for LinearMap.IsSymmetric.apply_eq_sum_eigenvalue_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:35.207544+00:00
-- url     : https://prove2.me/submissions/db2a0d81-7b99-4937-8074-d85817bde94d

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    T x =
      ∑ i : Fin n,
        (((hT.eigenvalues hn i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn i)) x := by
  calc
    T x =
        T (∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          hT.eigenvectorBasis hn i) := by
      rw [(hT.eigenvectorBasis hn).sum_repr x]
    _ = ∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          T (hT.eigenvectorBasis hn i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          (((hT.eigenvalues hn i : ℝ) : 𝕜) • hT.eigenvectorBasis hn i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hT.apply_eigenvectorBasis hn i]
    _ = ∑ i : Fin n,
        (((hT.eigenvalues hn i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (hT.eigenvectorBasis hn i) x •
            (((hT.eigenvalues hn i : ℝ) : 𝕜) • hT.eigenvectorBasis hn i) =
          ((hT.eigenvalues hn i : ℝ) : 𝕜) •
            (inner 𝕜 (hT.eigenvectorBasis hn i) x • hT.eigenvectorBasis hn i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • hT.eigenvectorBasis hn i) (mul_comm _ _)
end LinearMap.IsSymmetric
