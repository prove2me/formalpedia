-- Prove2me | Theorems.hex_1f.hex_d3.Thm_NRR_AAK_referenceCoordinateMap_hasPositive_iff
-- name    : NRR.AAK.referenceCoordinateMap_hasPositive_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:10.484651+00:00
-- url     : https://prove2.me/theorems/1fd3f392-85db-5e0d-b00f-2a64527fe448
-- title:
--   AAK: reference Coordinate Map has Positive iff
-- statement:
--   Positive zeros of the lifted reference map are exactly the ordinary S5 reference zeros.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L82-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L82-L94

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

theorem NRR.AAK.referenceCoordinateMap_hasPositive_iff
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (referenceCoordinateMap hp).HasPositiveInteriorZero hp s ↔
      (ReferenceAffineOrbitCount.referenceMap hp).HasInteriorZero s := by sorry
