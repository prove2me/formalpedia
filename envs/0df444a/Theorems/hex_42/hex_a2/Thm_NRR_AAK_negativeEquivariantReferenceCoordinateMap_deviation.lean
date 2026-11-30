-- Prove2me | Theorems.hex_42.hex_a2.Thm_NRR_AAK_negativeEquivariantReferenceCoordinateMap_deviation
-- name    : NRR.AAK.negativeEquivariantReferenceCoordinateMap_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:40.901131+00:00
-- url     : https://prove2.me/theorems/42a20b33-d237-5074-b1ce-1b2f7e5c34db
-- title:
--   AAK: negative Equivariant Reference Coordinate Map deviation
-- statement:
--   The AAK construction uses the negative Equivariant Reference Coordinate Map deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L181-L190
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L181-L190

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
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
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}

theorem NRR.AAK.negativeEquivariantReferenceCoordinateMap_deviation
    (hp : Nat.Prime p) :
    (negativeEquivariantReferenceCoordinateMap hp).deviation hp =
      ReferenceAffineOrbitCount.referenceMap hp := by sorry
