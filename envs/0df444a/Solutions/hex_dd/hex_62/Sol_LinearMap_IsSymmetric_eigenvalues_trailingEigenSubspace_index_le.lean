-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_trailingEigenSubspace_index_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:38.917157+00:00
-- url     : https://prove2.me/submissions/ef8f58fd-d7bf-412c-8a4c-e04402291342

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
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (n - i.1)) :
    hT.eigenvalues hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j) ≤
      hT.eigenvalues hn i := by
  have hij : i ≤ (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j : Fin n) := by
    change i.1 ≤ (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j : Fin n).1
    simp [Fin.natAdd_castLEEmb]
    omega
  exact hT.eigenvalues_antitone hn hij
end LinearMap.IsSymmetric
