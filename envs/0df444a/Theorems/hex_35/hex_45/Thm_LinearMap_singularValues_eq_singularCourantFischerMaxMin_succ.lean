-- Prove2me | Theorems.hex_35.hex_45.Thm_LinearMap_singularValues_eq_singularCourantFischerMaxMin_succ
-- name    : LinearMap.singularValues_eq_singularCourantFischerMaxMin_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:45.565421+00:00
-- url     : https://prove2.me/theorems/3545d47e-588a-5ba2-a287-09e2621698e5
-- title:
--   Linear Map: singular Values eq singular Courant Fischer Max Min succ
-- statement:
--   Indexed `max_dim min` side of HDP Corollary 4.1.7, using zero-based `Fin n` indices:
--   the `i`th singular value is the largest possible minimum singular quotient over
--   `(i + 1)`-dimensional subspaces of the domain.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1369-L1428
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1369-L1428

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularValues_eq_singularCourantFischerMaxMin_succ
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMaxMin T (i.1 + 1) := by sorry
