-- Prove2me | Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
-- name    : LinearMap.IsSymmetric.finrank_leadingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:59.983175+00:00
-- url     : https://prove2.me/theorems/44c7753b-c44f-5208-9c32-3abeaa08c0e4
-- title:
--   Is Symmetric: finrank leading Eigen Subspace
-- statement:
--   The leading eigenspace has the requested dimension.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L744-L751
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L744-L751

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

theorem LinearMap.IsSymmetric.finrank_leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) :
    finrank 𝕜 (hT.leadingEigenSubspace hn hk) = k := by sorry
