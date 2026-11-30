-- Prove2me | Theorems.hex_1d.hex_88.Thm_LinearMap_IsSymmetric_leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
-- name    : LinearMap.IsSymmetric.leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:29.758543+00:00
-- url     : https://prove2.me/theorems/1d88af63-bf84-53e3-9d45-cb3612cd6ded
-- title:
--   Is Symmetric: leading Eigen Subspace orthogonal le trailing Eigen Subspace
-- statement:
--   The orthogonal complement of the leading eigenspace through index `i - 1` is contained in the
--   trailing eigenspace from index `i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L82-L97
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L82-L97

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {S : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
    (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    (hS.leadingEigenSubspace hn (Nat.le_of_lt i.2))ᗮ ≤ hS.trailingEigenSubspace hn i := by sorry
