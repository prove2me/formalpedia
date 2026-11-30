-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry.lowerMiddleCollar_lowerFacetTargets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:26.391157+00:00
-- url     : https://prove2.me/submissions/f63a56b8-d8e5-44d7-ba85-7773520ef4d4

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Theorems.hex_7d.hex_b3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBFacetGeometry_lowerCollar_lowerFacetTargets
import Theorems.hex_a2.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFacetTargetComposition_lowerFacetTargets_combined_left


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollarComposeDescribed
open CompatibleRefinedChartHomotopy
open CompatibleRefinedChartHomotopyPrism
open ChartMapCollarRepresentation
open EndpointStackIteratedAffinePullback
open RelativeSubdivisionEndpointCollar
open RelativeCollarMiddlePrismEndpoints
open StableFullCollarOriginMargin
open StableFullCollarConstructionAffinePullback
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open RouteBEndpointFacetTargets
open RouteBFacetTargetComposition
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.RouteB
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
theorem _root_.solution
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (L : Nat) :
    LowerFacetTargets hp (lowerMiddleCollar hp A0 A1 L).cells
      (lowerMiddleAssignment hp F0 F1 H A0 A1 L) :=
  lowerFacetTargets_combined_left hp (lowerCollar hp A0 A1 L).cells
    (middleCollar hp A0 A1 L).cells (lowerAssignment hp A0 A1 L)
    (middleAssignment hp F0 F1 H A0 A1 L) (lowerSeam hp F0 F1 H A0 A1 L)
    (lowerCollar_lowerFacetTargets hp A0 A1 L)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
