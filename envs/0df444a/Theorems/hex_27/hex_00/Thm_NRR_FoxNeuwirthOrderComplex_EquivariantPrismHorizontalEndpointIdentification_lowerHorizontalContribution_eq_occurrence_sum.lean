-- Prove2me | Theorems.hex_27.hex_00.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerHorizontalContribution_eq_occurrence_sum
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerHorizontalContribution_eq_occurrence_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:01.812957+00:00
-- url     : https://prove2.me/theorems/27009003-1ee9-57c1-8b11-1680007b48fb
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: lower Horizontal Contribution eq occurrence sum
-- statement:
--   Occurrence expansion of the lower-horizontal signature contribution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L170-L238
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L170-L238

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerHorizontalContribution_eq_occurrence_sum
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L) :
    lowerHorizontalContribution hp N L a =
      ∑ o : FacetOccurrence hp N L,
        occurrenceCoefficient hp N L o *
          lowerHorizontalMapWeight hp N L a (occurrenceFacetMap hp N L o) := by sorry
