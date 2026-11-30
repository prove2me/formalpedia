-- Prove2me | Theorems.hex_32.hex_1e.Thm_NRR_FoxNeuwirthTopCellModelPoint_isCompact_cellCarrier
-- name    : NRR.FoxNeuwirthTopCellModelPoint.isCompact_cellCarrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:17.641282+00:00
-- url     : https://prove2.me/theorems/321ebc08-fd01-5bdc-84d5-979776b5402e
-- title:
--   Fox Neuwirth Top Cell Model Point: is Compact cell Carrier
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the is Compact cell Carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L75-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L75-L79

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

theorem NRR.FoxNeuwirthTopCellModelPoint.isCompact_cellCarrier (c : FoxNeuwirthTopCell p) :
    IsCompact (cellCarrier c) := by sorry
