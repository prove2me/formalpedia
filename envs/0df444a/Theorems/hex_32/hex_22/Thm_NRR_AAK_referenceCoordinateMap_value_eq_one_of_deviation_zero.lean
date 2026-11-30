-- Prove2me | Theorems.hex_32.hex_22.Thm_NRR_AAK_referenceCoordinateMap_value_eq_one_of_deviation_zero
-- name    : NRR.AAK.referenceCoordinateMap_value_eq_one_of_deviation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:10.323977+00:00
-- url     : https://prove2.me/theorems/322251e8-a212-5c3b-bf62-3a32a0865701
-- title:
--   AAK: reference Coordinate Map value eq one of deviation zero
-- statement:
--   At a deviation zero of the lifted reference map, every full coordinate equals one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L59-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L59-L79

import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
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
open Geometry
open FoxNeuwirthOrderComplex
open FoxNeuwirthOrderComplex.AffinePrismObstruction
variable {p : Nat}

theorem NRR.AAK.referenceCoordinateMap_value_eq_one_of_deviation_zero
    (hp : Nat.Prime p)
    (s : Simplex p (p - 1)) (w : StandardSimplex (p - 1))
    (hzero : ∀ r, ((referenceCoordinateMap hp).deviation hp).value s w r = 0) :
    ∀ i : Fin p, (referenceCoordinateMap hp).value s w i = 1 := by sorry
