-- Prove2me | Theorems.hex_32.hex_0c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_localLastIndex_side_ne_deleted
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.localLastIndex_side_ne_deleted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:57.611814+00:00
-- url     : https://prove2.me/theorems/320c64b9-4bf6-5690-802e-02d8f020482b
-- title:
--   Endpoint Stack Last Vertex Core: local Last Index side ne deleted
-- statement:
--   Every non-apex vertex of a recursively embedded side selects a vertex of that side.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L123-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L123-L127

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.localLastIndex_side_ne_deleted
    (d : Nat) (k : Fin (d + 2)) (q : RelativeSubdivisionCylinderCombinatorics.Cell d) (i : Fin (d + 2)) :
    localLastIndex (d + 1) (RelativeSubdivisionCylinderCombinatorics.sideCell d k q) i.succ ≠ k := by sorry
