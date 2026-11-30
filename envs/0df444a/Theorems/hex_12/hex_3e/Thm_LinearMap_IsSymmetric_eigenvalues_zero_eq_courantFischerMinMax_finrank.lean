-- Prove2me | Theorems.hex_12.hex_3e.Thm_LinearMap_IsSymmetric_eigenvalues_zero_eq_courantFischerMinMax_finrank
-- name    : LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMinMax_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:18.188131+00:00
-- url     : https://prove2.me/theorems/123ece0b-fe9e-517b-85aa-6f1ad4daf77f
-- title:
--   Is Symmetric: eigenvalues zero eq courant Fischer Min Max finrank
-- statement:
--   Full-dimensional endpoint of the `min_dim max` side of HDP Theorem 4.1.6: the largest sorted
--   eigenvalue is the Courant-Fischer value obtained by ranging over full-dimensional subspaces.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1215-L1225
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1215-L1225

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

theorem LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMinMax_finrank {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMinMax T (n + 1) := by sorry
