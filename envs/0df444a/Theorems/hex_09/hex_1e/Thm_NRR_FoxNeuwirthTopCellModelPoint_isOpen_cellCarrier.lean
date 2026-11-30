-- Prove2me | Theorems.hex_09.hex_1e.Thm_NRR_FoxNeuwirthTopCellModelPoint_isOpen_cellCarrier
-- name    : NRR.FoxNeuwirthTopCellModelPoint.isOpen_cellCarrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:03.654002+00:00
-- url     : https://prove2.me/theorems/091e6a88-cb33-509b-b33e-d86701c96ac1
-- title:
--   Fox Neuwirth Top Cell Model Point: is Open cell Carrier
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the is Open cell Carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L70-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L70-L73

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

theorem NRR.FoxNeuwirthTopCellModelPoint.isOpen_cellCarrier (c : FoxNeuwirthTopCell p) :
    IsOpen (cellCarrier c) := by sorry
