-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry.upperCollar_upperPositiveSupportRaySafe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:02.659416+00:00
-- url     : https://prove2.me/submissions/676d037e-d9b1-4b3c-9b92-9848eae8b689

import Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
import Definitions.hex_7f.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFrozenSupportGeometry
import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Theorems.hex_66.hex_f3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_build_lowerPositiveSupportRaySafe
import Theorems.hex_ae.hex_56.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_upperSafe_reverse


set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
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
open RouteBFrozenSupportGeometry
open AffinePositiveRayBoundary
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
theorem _root_.solution
    (hp : Nat.Prime p)
    {F0 F1 : ZeroFreeMap hp}
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (L : Nat) :
    UpperPositiveSupportRaySafe hp (upperCollar hp A0 A1 L).cells
      (upperAssignment hp A0 A1 L) :=
  castEndpoint_property
    (P := fun _ _ D b => UpperPositiveSupportRaySafe hp D.cells b)
    (upperLevel_eq A0 A1 L) rfl
    (reverseEndpointCollar
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar)
    (reverseAssignment
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar.cells
      (build hp A1.toRegularApproximation (upperStackIndex A0 A1 L)).assignment)
    (upperSafe_reverse hp
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar.cells
      (build hp A1.toRegularApproximation (upperStackIndex A0 A1 L)).assignment
      (build_lowerPositiveSupportRaySafe hp A1 (upperStackIndex A0 A1 L)))
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
