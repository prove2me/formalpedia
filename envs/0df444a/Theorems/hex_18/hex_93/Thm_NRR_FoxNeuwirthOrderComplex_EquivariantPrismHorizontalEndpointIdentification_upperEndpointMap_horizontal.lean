-- Prove2me | Theorems.hex_18.hex_93.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_upperEndpointMap_horizontal
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.upperEndpointMap_horizontal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:02.614589+00:00
-- url     : https://prove2.me/theorems/1893d593-a53b-51a6-8b21-5ffe250e52bc
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: upper Endpoint Map horizontal
-- statement:
--   Upper endpoint maps are upper-horizontal and not lower-horizontal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L325-L335
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L325-L335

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.upperEndpointMap_horizontal
    (hp : Nat.Prime p) (sigma : Delta (p - 1) → Realization p) :
    MapIsUpperHorizontal (upperEndpointMap sigma) ∧
      ¬ MapIsLowerHorizontal (upperEndpointMap sigma) := by sorry
