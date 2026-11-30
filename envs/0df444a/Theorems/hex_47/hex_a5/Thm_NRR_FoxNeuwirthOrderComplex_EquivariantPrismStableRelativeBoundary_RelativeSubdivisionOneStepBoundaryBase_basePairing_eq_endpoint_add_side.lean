-- Prove2me | Theorems.hex_47.hex_a5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundaryBase_basePairing_eq_endpoint_add_side
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase.basePairing_eq_endpoint_add_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:17.980239+00:00
-- url     : https://prove2.me/theorems/47a572c3-15a6-5ef9-abba-a865151905d9
-- title:
--   Relative Subdivision One Step Boundary Base: base Pairing eq endpoint add side
-- statement:
--   The base pairing is the sum of its endpoint and recursive-side parts.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundaryBase.lean#L86-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundaryBase.lean#L86-L95

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase.basePairing_eq_endpoint_add_side
    (hp : Nat.Prime p) (N : Nat)
    (W : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet → ZMod p) :
    basePairing hp N W = endpointBasePairing hp N W + sideBasePairing hp N W := by sorry
