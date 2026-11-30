-- Prove2me | Theorems.hex_44.hex_8e.Thm_NRR_EMP_VariableBody_continuous_child_perimeters
-- name    : NRR.EMP.VariableBody.continuous_child_perimeters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:31.163373+00:00
-- url     : https://prove2.me/theorems/448e6338-e5f5-53e0-9278-d70b26a99c48
-- title:
--   Variable Body: continuous child perimeters
-- statement:
--   **Continuity of the child perimeter family.** The whole finite family of child perimeters
--   depends continuously on the parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L107-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L107-L113

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)

theorem NRR.EMP.VariableBody.continuous_child_perimeters :
    Continuous fun z : BodySpace K A × X =>
      fun i =>
        (BodySpace.toGeometryConvexBody
          (child sites hA hn z i)
          (child_lower_bound_pos hA hn)).perimeter := by sorry
