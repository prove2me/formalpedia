-- Prove2me | Theorems.hex_0a.hex_8e.Thm_NRR_FoxNeuwirthTopCellModelPoint_cellDimension_eq
-- name    : NRR.FoxNeuwirthTopCellModelPoint.cellDimension_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:26.448785+00:00
-- url     : https://prove2.me/theorems/0a8ec3eb-55d1-558b-a382-eebc17c47b48
-- title:
--   Fox Neuwirth Top Cell Model Point: cell Dimension eq
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the cell Dimension eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L100-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L100-L103

import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ}
open NRR.FoxNeuwirthTopCellModelPoint

theorem NRR.FoxNeuwirthTopCellModelPoint.cellDimension_eq
    (hp : Nat.Prime p) (c : FoxNeuwirthTopCell p) :
    cellDimension hp c = p - 1 := by sorry
