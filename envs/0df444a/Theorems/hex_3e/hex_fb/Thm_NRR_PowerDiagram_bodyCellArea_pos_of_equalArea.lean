-- Prove2me | Theorems.hex_3e.hex_fb.Thm_NRR_PowerDiagram_bodyCellArea_pos_of_equalArea
-- name    : NRR.PowerDiagram.bodyCellArea_pos_of_equalArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:09:48.931839+00:00
-- url     : https://prove2.me/theorems/3efb13d8-e20d-5b20-8d5c-f5ecbf74a869
-- title:
--   Power Diagram: body Cell Area pos of equal Area
-- statement:
--   **Positive area of an equal‑area restricted power cell.** With `0 < n` and `0 < K.area`,
--   if the weights are equal‑area then every restricted cell has strictly positive area, equal to
--   the average `K.area / n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerCellPositiveArea.lean#L31-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerCellPositiveArea.lean#L31-L41

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellArea_pos_of_equalArea
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n)
    (hK : 0 < K.area)
    (hw : EMP.IsEqualAreaWeight K s w)
    (i : Fin n) :
    0 < PowerDiagram.bodyCellArea K s w i := by sorry
