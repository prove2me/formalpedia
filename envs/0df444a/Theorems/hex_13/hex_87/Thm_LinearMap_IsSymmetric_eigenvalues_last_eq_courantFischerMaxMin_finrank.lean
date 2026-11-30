-- Prove2me | Theorems.hex_13.hex_87.Thm_LinearMap_IsSymmetric_eigenvalues_last_eq_courantFischerMaxMin_finrank
-- name    : LinearMap.IsSymmetric.eigenvalues_last_eq_courantFischerMaxMin_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:22.776018+00:00
-- url     : https://prove2.me/theorems/1387136c-ebde-5b1a-a397-1d73836fcea9
-- title:
--   Is Symmetric: eigenvalues last eq courant Fischer Max Min finrank
-- statement:
--   Full-dimensional endpoint of the `max_dim min` side of HDP Theorem 4.1.6: the smallest sorted
--   eigenvalue is the Courant-Fischer value obtained by ranging over full-dimensional subspaces.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1231-L1241
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1231-L1241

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

theorem LinearMap.IsSymmetric.eigenvalues_last_eq_courantFischerMaxMin_finrank {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) = LinearMap.courantFischerMaxMin T (n + 1) := by sorry
