-- Prove2me | Theorems.hex_47.hex_36.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_localLastIndex_eq_of_spatial_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.localLastIndex_eq_of_spatial_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:48.569379+00:00
-- url     : https://prove2.me/theorems/473606f4-05b9-5691-a550-25593c20631d
-- title:
--   Endpoint Stack Last Vertex Core: local Last Index eq of spatial eq
-- statement:
--   Local occurrences with the same spatial barycentric point have the same selected index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L116-L120
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L116-L120

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.localLastIndex_eq_of_spatial_eq
    {q r : RelativeSubdivisionCylinderCombinatorics.Cell d} {i j : Fin (d + 2)}
    (h : (RelativeSubdivisionCylinderCombinatorics.vertex d q i).1 = (RelativeSubdivisionCylinderCombinatorics.vertex d r j).1) :
    localLastIndex d q i = localLastIndex d r j := by sorry
