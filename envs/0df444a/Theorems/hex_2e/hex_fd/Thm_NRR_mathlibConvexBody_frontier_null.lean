-- Prove2me | Theorems.hex_2e.hex_fd.Thm_NRR_mathlibConvexBody_frontier_null
-- name    : NRR.mathlibConvexBody_frontier_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:08.755825+00:00
-- url     : https://prove2.me/theorems/2efd53b7-d125-5b00-852d-8ada5d21d967
-- title:
--   NRR: mathlib Convex Body frontier null
-- statement:
--   Root-body form: the frontier of any Mathlib `ConvexBody Plane` is Lebesgue-null.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L43-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L43-L45

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR

theorem NRR.mathlibConvexBody_frontier_null (C : _root_.ConvexBody Plane) :
    volume (frontier (C : Set Plane)) = 0 := by sorry
