-- Prove2me | Theorems.hex_25.hex_f4.Thm_NRR_FoxNeuwirthTopCellModelPoint_injective_cellParam
-- name    : NRR.FoxNeuwirthTopCellModelPoint.injective_cellParam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:54.919161+00:00
-- url     : https://prove2.me/theorems/25f40573-7eae-5937-b4a8-cb949337e555
-- title:
--   Fox Neuwirth Top Cell Model Point: injective cell Param
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the injective cell Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L49-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L49-L52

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

theorem NRR.FoxNeuwirthTopCellModelPoint.injective_cellParam (c : FoxNeuwirthTopCell p) :
    Function.Injective (cellParam c) := by sorry
