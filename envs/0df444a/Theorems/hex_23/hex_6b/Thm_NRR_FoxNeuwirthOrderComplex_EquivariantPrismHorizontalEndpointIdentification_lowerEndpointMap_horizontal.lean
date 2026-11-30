-- Prove2me | Theorems.hex_23.hex_6b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerEndpointMap_horizontal
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerEndpointMap_horizontal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:44.937145+00:00
-- url     : https://prove2.me/theorems/236b7e05-4be4-5ca9-b33c-9773a59fb741
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: lower Endpoint Map horizontal
-- statement:
--   Lower endpoint maps are lower-horizontal and not upper-horizontal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L312-L322
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L312-L322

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerEndpointMap_horizontal
    (hp : Nat.Prime p) (sigma : Delta (p - 1) → Realization p) :
    MapIsLowerHorizontal (lowerEndpointMap sigma) ∧
      ¬ MapIsUpperHorizontal (lowerEndpointMap sigma) := by sorry
