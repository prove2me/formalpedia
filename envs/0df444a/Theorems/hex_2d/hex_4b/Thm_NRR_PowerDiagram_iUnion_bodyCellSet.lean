-- Prove2me | Theorems.hex_2d.hex_4b.Thm_NRR_PowerDiagram_iUnion_bodyCellSet
-- name    : NRR.PowerDiagram.iUnion_bodyCellSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:50:36.241236+00:00
-- url     : https://prove2.me/theorems/2d4b2129-548f-5749-af1f-31d2ef917c00
-- title:
--   Power Diagram: i Union body Cell Set
-- statement:
--   The restricted power cells cover the body `K`. Requires at least one site (`[NeZero n]`):
--   the full cells cover the plane by `iUnion_cell`, so intersecting with `K` recovers `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L43-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L43-L46

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.iUnion_bodyCellSet [NeZero n] (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (w : Fin n → ℝ) :
    ⋃ i, bodyCellSet K s w i = (K : Set Plane) := by sorry
