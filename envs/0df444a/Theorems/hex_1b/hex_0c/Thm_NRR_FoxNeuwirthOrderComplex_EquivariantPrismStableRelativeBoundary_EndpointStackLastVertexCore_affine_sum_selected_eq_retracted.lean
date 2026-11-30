-- Prove2me | Theorems.hex_1b.hex_0c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_affine_sum_selected_eq_retracted
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.affine_sum_selected_eq_retracted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:42.255836+00:00
-- url     : https://prove2.me/theorems/1b0cfaa3-ba37-5bd2-9b63-bad04b30d4f8
-- title:
--   Endpoint Stack Last Vertex Core: affine sum selected eq retracted
-- statement:
--   Regrouping identity for affine values after the last-vertex retraction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L213-L227
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L213-L227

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.affine_sum_selected_eq_retracted
    {n : Nat}
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d) (w : Delta (d + 1))
    (V : Fin (d + 1) → Fin n → Real) :
    (fun c => ∑ i : Fin (d + 2), w i * V (localLastIndex d q i) c) =
      fun c => ∑ j : Fin (d + 1), retractedWeight d q w j * V j c := by sorry
