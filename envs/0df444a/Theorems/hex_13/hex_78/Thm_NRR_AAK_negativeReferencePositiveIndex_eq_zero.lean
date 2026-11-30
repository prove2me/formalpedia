-- Prove2me | Theorems.hex_13.hex_78.Thm_NRR_AAK_negativeReferencePositiveIndex_eq_zero
-- name    : NRR.AAK.negativeReferencePositiveIndex_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:51.851305+00:00
-- url     : https://prove2.me/theorems/1378568f-dd8a-5a84-8d29-a8bf2bd1fe8b
-- title:
--   AAK: negative Reference Positive Index eq zero
-- statement:
--   The negative reference has zero positive local-index cochain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L71-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L71-L76

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open FoxNeuwirthOrderComplex
variable {p : Nat}

theorem NRR.AAK.negativeReferencePositiveIndex_eq_zero
    (hp : Nat.Prime p) :
    AffinePrismObstruction.positiveIndex hp (negativeReferenceCoordinateMap hp) = 0 := by sorry
