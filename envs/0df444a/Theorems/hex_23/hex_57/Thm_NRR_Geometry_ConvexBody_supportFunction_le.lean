-- Prove2me | Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le
-- name    : NRR.Geometry.ConvexBody.supportFunction_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:25.223403+00:00
-- url     : https://prove2.me/theorems/235763df-4400-5096-aa76-d950614e3c79
-- title:
--   Convex Body: support Function le
-- statement:
--   **Least upper bound.** If `a` bounds every inner product over `K`, then it bounds the support
--   function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L94-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L94-L99

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_le (K : ConvexBody E) {u : E} {a : ℝ}
    (ha : ∀ x ∈ (K : Set E), (inner ℝ x u : ℝ) ≤ a) :
    supportFunction K u ≤ a := by sorry
