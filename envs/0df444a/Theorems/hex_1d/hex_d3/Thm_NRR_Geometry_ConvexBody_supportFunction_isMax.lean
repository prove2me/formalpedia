-- Prove2me | Theorems.hex_1d.hex_d3.Thm_NRR_Geometry_ConvexBody_supportFunction_isMax
-- name    : NRR.Geometry.ConvexBody.supportFunction_isMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:05:44.991845+00:00
-- url     : https://prove2.me/theorems/1dd345ba-e33e-526f-adcc-96673bb2f871
-- title:
--   Convex Body: support Function is Max
-- statement:
--   **Support maximiser.** For every direction `u` there is a point of `K` attaining the support
--   function, and it is a maximiser of `x ↦ ⟪x, u⟫` over `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L51-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L51-L58

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_isMax (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E),
      (inner ℝ x u : ℝ) = supportFunction K u ∧
      ∀ y ∈ (K : Set E), (inner ℝ y u : ℝ) ≤ (inner ℝ x u : ℝ) := by sorry
