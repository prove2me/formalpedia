-- Prove2me | Theorems.hex_04.hex_0a.Thm_telescoping_bound
-- name    : telescoping_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:43.270137+00:00
-- url     : https://prove2.me/theorems/040a2468-a126-589e-894f-b987599e5743
-- title:
--   telescoping bound: telescoping bound
-- statement:
--   The telescoping property: if we have approximations at levels k and k+1,
--       the distance between them is bounded by 2 * eps_k.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L125-L133
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L125-L133

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem telescoping_bound {D : ℝ} (k : ℕ)
    {x y_k : A} (hy_k_near : dist x y_k ≤ dyadicScale D k)
    {y_k1 : A} (hy_k1_near : dist x y_k1 ≤ dyadicScale D (k + 1)) :
    dist y_k y_k1 ≤ dyadicScale D k + dyadicScale D (k + 1) := by sorry
