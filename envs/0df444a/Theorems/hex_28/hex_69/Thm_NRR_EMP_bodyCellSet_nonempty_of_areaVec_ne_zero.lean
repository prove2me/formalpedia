-- Prove2me | Theorems.hex_28.hex_69.Thm_NRR_EMP_bodyCellSet_nonempty_of_areaVec_ne_zero
-- name    : NRR.EMP.bodyCellSet_nonempty_of_areaVec_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:08.489571+00:00
-- url     : https://prove2.me/theorems/2869936d-f80e-53c6-bb1b-8e79901397c7
-- title:
--   EMP: body Cell Set nonempty of area Vec ne zero
-- statement:
--   A nonzero restricted-cell area implies that the restricted cell is nonempty.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L84-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L84-L97

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.bodyCellSet_nonempty_of_areaVec_ne_zero
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → Real)
    (i : Fin n) (hi : EMP.areaVec K s w i ≠ 0) :
    (PowerDiagram.bodyCellSet K s w i).Nonempty := by sorry
