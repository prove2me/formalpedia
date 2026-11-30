-- Prove2me | Theorems.hex_15.hex_9e.Thm_LinearMap_IsSymmetric_eigenvalues_le_leadingEigenSubspace_index
-- name    : LinearMap.IsSymmetric.eigenvalues_le_leadingEigenSubspace_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:02.787383+00:00
-- url     : https://prove2.me/theorems/159e2eb0-d344-5f6b-a939-2f1276b51eeb
-- title:
--   Is Symmetric: eigenvalues le leading Eigen Subspace index
-- statement:
--   The eigenvalues attached to the leading eigenspace are all at least the endpoint `i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L810-L816
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L810-L816

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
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

theorem LinearMap.IsSymmetric.eigenvalues_le_leadingEigenSubspace_index {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (i.1 + 1)) :
    hT.eigenvalues hn i ≤
      hT.eigenvalues hn (Fin.castLE (Nat.succ_le_of_lt i.2) j) := by sorry
