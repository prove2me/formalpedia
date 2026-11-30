-- Prove2me | Theorems.hex_3e.hex_fb.Thm_NRR_PowerDiagram_bodyCellSet_eq_of_equalArea_of_weightDifference_max
-- name    : NRR.PowerDiagram.bodyCellSet_eq_of_equalArea_of_weightDifference_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:17:20.926142+00:00
-- url     : https://prove2.me/theorems/3efb67ea-676b-58f7-9522-38c0dd5cd268
-- title:
--   Power Diagram: body Cell Set eq of equal Area of weight Difference max
-- statement:
--   For two equal-area weight vectors, a coordinate at which `w' - w` is maximal has exactly
--   the same restricted power cell for both vectors.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCellRigidity.lean#L48-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCellRigidity.lean#L48-L80

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
open NRR.PowerDiagram

theorem NRR.PowerDiagram.bodyCellSet_eq_of_equalArea_of_weightDifference_max
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w')
    (i : Fin n)
    (hmax : ∀ j, w' j - w j ≤ w' i - w i) :
    PowerDiagram.bodyCellSet K s w i = PowerDiagram.bodyCellSet K s w' i := by sorry
