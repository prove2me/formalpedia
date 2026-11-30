-- Prove2me | Theorems.hex_2b.hex_a2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarMiddlePrismEndpointsCore_lowerOccurrence_isLower
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.lowerOccurrence_isLower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:30.497589+00:00
-- url     : https://prove2.me/theorems/2ba21953-d5ff-542c-a56e-ac43bc3ca976
-- title:
--   Relative Collar Middle Prism Endpoints Core: lower Occurrence is Lower
-- statement:
--   The lower occurrence is horizontal at time zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L187-L205
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L187-L205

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.lowerOccurrence_isLower
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) :
    (RelativeCollarMiddlePrism.cellSystem hp N L).IsLowerFacetOccurrence
      (lowerOccurrence hp N L q eta) := by sorry
