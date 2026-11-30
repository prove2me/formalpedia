-- Prove2me | Theorems.hex_00.hex_a9.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageCell_bottomPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_bottomPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:23.052149+00:00
-- url     : https://prove2.me/theorems/00a9d428-13b6-5e52-b397-4a55f9192b0a
-- title:
--   Maximal Flag Code: stage Cell bottom Partner
-- statement:
--   The bottom partner gives the same cell at every positive stage.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L476-L482
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L476-L482

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_bottomPartner
    (hp : Nat.Prime p) (z : Code p) {j : Fin p} (hj : 0 < j.1) :
    stageCell (bottomPartner hp z) j = stageCell z j := by sorry
