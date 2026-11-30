-- Prove2me | Theorems.hex_21.hex_a1.Thm_NRR_AAK_negativeEquivariantReferenceCoordinateMap_global_neg
-- name    : NRR.AAK.negativeEquivariantReferenceCoordinateMap_global_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:38.944063+00:00
-- url     : https://prove2.me/theorems/21a19e7f-f6ac-582f-a816-5132af81c5b3
-- title:
--   AAK: negative Equivariant Reference Coordinate Map global neg
-- statement:
--   The AAK construction uses the negative Equivariant Reference Coordinate Map global neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L271-L291
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L271-L291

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

theorem NRR.AAK.negativeEquivariantReferenceCoordinateMap_global_neg
    (hp : Nat.Prime p) :
    ∀ x : Realization p, ∀ i : Fin p,
      (negativeEquivariantReferenceCoordinateMap hp).globalValue x i < 0 := by sorry
