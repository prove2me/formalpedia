-- Prove2me | solution 1 for LinearMap.IsSymmetric.finrank_trailingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:21.942286+00:00
-- url     : https://prove2.me/submissions/ddf030f3-8540-466b-a6e7-5ee0f02b5cff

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
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    finrank 𝕜 (hT.trailingEigenSubspace hn i) = n - i.1 := by
  unfold trailingEigenSubspace
  rw [finrank_span_eq_card]
  · simp
  · exact (hT.eigenvectorBasis hn).toBasis.linearIndependent.comp
      (fun j : Fin (n - i.1) => Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j)
      (Fin.natAdd_castLEEmb (Nat.sub_le n i.1)).injective
end LinearMap.IsSymmetric
