-- Prove2me | Theorems.hex_2d.hex_56.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerHorizontalContribution_eq_neg_lowerEndpointRefinedCount
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerHorizontalContribution_eq_neg_lowerEndpointRefinedCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:25.478463+00:00
-- url     : https://prove2.me/theorems/2d567ba7-9d22-5545-8765-978f5d008b08
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: lower Horizontal Contribution eq neg lower Endpoint Refined Count
-- statement:
--   The lower horizontal contribution is the negative of the refined lower endpoint count.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L534-L626
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L534-L626

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
set_option maxHeartbeats 1000000

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerHorizontalContribution_eq_neg_lowerEndpointRefinedCount
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L) :
    lowerHorizontalContribution hp N L a =
      -lowerEndpointRefinedCount hp N L a := by sorry
