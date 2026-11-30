-- Prove2me | Theorems.hex_2d.hex_0b.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
-- name    : LinearMap.IsSymmetric.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:05.97016+00:00
-- url     : https://prove2.me/theorems/2d0b00d8-d5c9-5e2e-8461-581a175de79f
-- title:
--   Is Symmetric: exists ne zero mem inf trailing Eigen Subspace of finrank eq succ
-- statement:
--   Any `(i + 1)`-dimensional subspace intersects the trailing eigenspace nontrivially. This is the
--   dimension-counting half of the upper bound for the `max_dim min` Courant-Fischer formula.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L786-L793
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L786-L793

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

theorem LinearMap.IsSymmetric.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    (U : Submodule 𝕜 E) (hU : finrank 𝕜 U = i.1 + 1) :
    ∃ x : E, x ∈ U ∧ x ∈ hT.trailingEigenSubspace hn i ∧ x ≠ 0 := by sorry
