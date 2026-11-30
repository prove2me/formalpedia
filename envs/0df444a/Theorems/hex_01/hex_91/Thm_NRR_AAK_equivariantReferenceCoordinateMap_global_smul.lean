-- Prove2me | Theorems.hex_01.hex_91.Thm_NRR_AAK_equivariantReferenceCoordinateMap_global_smul
-- name    : NRR.AAK.equivariantReferenceCoordinateMap_global_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:52.130932+00:00
-- url     : https://prove2.me/theorems/01910839-ee71-5096-a6f3-2e8e7482b54d
-- title:
--   AAK: equivariant Reference Coordinate Map global smul
-- statement:
--   The global full-coordinate reference map is prime-equivariant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L67-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L67-L104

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

theorem NRR.AAK.equivariantReferenceCoordinateMap_global_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (x : Realization p) :
    (equivariantReferenceCoordinateMap hp).globalValue (g • x) =
      g • (equivariantReferenceCoordinateMap hp).globalValue x := by sorry
