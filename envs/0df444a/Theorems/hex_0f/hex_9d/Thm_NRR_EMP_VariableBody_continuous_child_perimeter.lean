-- Prove2me | Theorems.hex_0f.hex_9d.Thm_NRR_EMP_VariableBody_continuous_child_perimeter
-- name    : NRR.EMP.VariableBody.continuous_child_perimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:15.959797+00:00
-- url     : https://prove2.me/theorems/0f9df6fa-d0b1-59a8-b2ef-1f2806e2ab6f
-- title:
--   Variable Body: continuous child perimeter
-- statement:
--   **Continuity of the child perimeter.** The planar (Cauchy) perimeter of each child's solid
--   bridge varies continuously, as a direct composition:
--   `continuous_child`, `BodySpace.continuous_perimeter` at lower bound `A / (n : ℝ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L97-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L97-L103

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)

theorem NRR.EMP.VariableBody.continuous_child_perimeter (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      (BodySpace.toGeometryConvexBody
        (child sites hA hn z i)
        (child_lower_bound_pos hA hn)).perimeter := by sorry
