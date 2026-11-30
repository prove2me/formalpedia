-- Prove2me | Theorems.hex_15.hex_e7.Thm_NRR_Geometry_ConvexBody_exists_isMaxOn_inner
-- name    : NRR.Geometry.ConvexBody.exists_isMaxOn_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:10.590291+00:00
-- url     : https://prove2.me/theorems/15e7e0bd-5f67-4a63-952d-73c32db92c3a
-- title:
--   Convex Body: exists is Max On inner
-- statement:
--   The linear functional `x ↦ ⟪x, u⟫` attains its maximum on the (compact, nonempty) body `K`:
--   there is a point of `K` that is a maximiser. This is the compactness core of the API.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L58-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L58-L60

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.exists_isMaxOn_inner (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E), IsMaxOn (fun y : E => (inner ℝ y u : ℝ)) (K : Set E) x := by sorry
