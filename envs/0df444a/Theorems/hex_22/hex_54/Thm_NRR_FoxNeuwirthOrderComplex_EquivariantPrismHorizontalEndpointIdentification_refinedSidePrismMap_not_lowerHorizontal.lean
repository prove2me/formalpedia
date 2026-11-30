-- Prove2me | Theorems.hex_22.hex_54.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_refinedSidePrismMap_not_lowerHorizontal
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.refinedSidePrismMap_not_lowerHorizontal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:00.547116+00:00
-- url     : https://prove2.me/theorems/22544ad7-3d62-52e7-b318-cd4a78829827
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: refined Side Prism Map not lower Horizontal
-- statement:
--   A refined staircase side map is never lower-horizontal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L438-L482
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L438-L482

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.refinedSidePrismMap_not_lowerHorizontal
    (hp : Nat.Prime (p + 1)) (N : Nat) (orbit : TopCell hp N)
    (r : Fin (p + 1)) (h : Fin p)
    (L : Nat) (eta : Fin L → Equiv.Perm (Fin (p + 1))) :
    ¬ MapIsLowerHorizontal (fun x =>
      sidePrismMap p (RefinedAffineMap.chart hp N orbit) r h
        (affineCompMap p L eta x)) := by sorry
