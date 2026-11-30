-- Prove2me | Theorems.hex_36.hex_7b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarMiddlePrismEndpointsCore_upperStaircaseFacet_indices
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.upperStaircaseFacet_indices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:27.923703+00:00
-- url     : https://prove2.me/theorems/367b2812-c288-504f-9ab1-b295b7868b03
-- title:
--   Relative Collar Middle Prism Endpoints Core: upper Staircase Facet indices
-- statement:
--   In an unrefined staircase simplex, a facet is entirely at time one only when it is the initial
--   facet of the initial staircase simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L76-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L76-L101

import Definitions.hex_26.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrism
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open SphereOddDegree
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore
open EndpointFaceRefinement
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismVertexParameters
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open ExplicitAffineRelativeCollar
open RelativeCollarMiddlePrism
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.upperStaircaseFacet_indices
    (hp : Nat.Prime p) (k : Fin p) (j : Fin (p + 1))
    (h : ∀ i : Fin p, staircaseTime k (j.succAbove i) = 1) :
    k = (⟨0, hp.pos⟩ : Fin p) ∧ j = 0 := by sorry
