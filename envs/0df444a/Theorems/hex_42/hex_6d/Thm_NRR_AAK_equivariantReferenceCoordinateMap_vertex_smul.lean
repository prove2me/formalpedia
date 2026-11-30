-- Prove2me | Theorems.hex_42.hex_6d.Thm_NRR_AAK_equivariantReferenceCoordinateMap_vertex_smul
-- name    : NRR.AAK.equivariantReferenceCoordinateMap_vertex_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:38.316119+00:00
-- url     : https://prove2.me/theorems/426d8595-76df-5a12-8468-6a1c0f0ae0c9
-- title:
--   AAK: equivariant Reference Coordinate Map vertex smul
-- statement:
--   Vertex data transform by coordinate relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L57-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L57-L64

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

theorem NRR.AAK.equivariantReferenceCoordinateMap_vertex_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (c : BarredPermutation p) (i : Fin p) :
    (equivariantReferenceCoordinateMap hp).vertexValue (g • c) i =
      (equivariantReferenceCoordinateMap hp).vertexValue c
        ((PrimeSymmetry.toPerm hp g).symm i) := by sorry
