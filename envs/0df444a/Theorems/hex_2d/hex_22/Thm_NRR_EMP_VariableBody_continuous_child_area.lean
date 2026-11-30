-- Prove2me | Theorems.hex_2d.hex_22.Thm_NRR_EMP_VariableBody_continuous_child_area
-- name    : NRR.EMP.VariableBody.continuous_child_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:35.076807+00:00
-- url     : https://prove2.me/theorems/2d22c9e1-ede1-5531-a56c-58a26ffa81f7
-- title:
--   Variable Body: continuous child area
-- statement:
--   **Continuity of the child area.** The area of each child varies continuously in the parameter,
--   by composing `continuous_child` with the continuous area map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L88-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L88-L92

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)

theorem NRR.EMP.VariableBody.continuous_child_area (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      (child sites hA hn z i).body.area := by sorry
