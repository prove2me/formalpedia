-- Prove2me | Theorems.hex_36.hex_f9.Thm_NRR_Geometry_ConvexBody_exists_point_strictly_inside_ball
-- name    : NRR.Geometry.ConvexBody.exists_point_strictly_inside_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:13:43.017152+00:00
-- url     : https://prove2.me/theorems/36f93ea2-8da5-5a1f-9755-c79b91fdc60f
-- title:
--   Convex Body: exists point strictly inside ball
-- statement:
--   A halfspace-friendly restatement of `exists_closedBall_subset`: a convex body contains a
--   closed metric ball of positive radius.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L78-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L78-L80

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.exists_point_strictly_inside_ball (K : ConvexBody E) :
    ∃ x r, 0 < r ∧ Metric.closedBall x r ⊆ (K : Set E) := by sorry
