-- Prove2me | Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_exists_closedBall_subset
-- name    : NRR.Geometry.ConvexBody.exists_closedBall_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:45.042218+00:00
-- url     : https://prove2.me/theorems/2357c5b4-11ac-5ecd-8a14-d8ec958dd1e4
-- title:
--   Convex Body: exists closed Ball subset
-- statement:
--   A convex body contains a closed metric ball of positive radius.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L70-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L70-L74

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.exists_closedBall_subset (K : ConvexBody E) :
    ∃ x : E, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (K : Set E) := by sorry
