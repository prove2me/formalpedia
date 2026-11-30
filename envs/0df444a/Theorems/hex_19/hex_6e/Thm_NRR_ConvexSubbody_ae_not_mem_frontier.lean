-- Prove2me | Theorems.hex_19.hex_6e.Thm_NRR_ConvexSubbody_ae_not_mem_frontier
-- name    : NRR.ConvexSubbody.ae_not_mem_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:18:10.294963+00:00
-- url     : https://prove2.me/theorems/196eab76-bd61-5598-9cf4-d66c0d8132ec
-- title:
--   Convex Subbody: ae not mem frontier
-- statement:
--   Almost every point of the plane lies outside the frontier of a convex subbody. This is the
--   exceptional-set lemma consumed by dominated-convergence arguments for membership and area
--   continuity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L35-L38
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L35-L38

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.ae_not_mem_frontier (C : ConvexSubbody K) :
    ∀ᵐ x ∂volume, x ∉ frontier (C.body : Set Plane) := by sorry
