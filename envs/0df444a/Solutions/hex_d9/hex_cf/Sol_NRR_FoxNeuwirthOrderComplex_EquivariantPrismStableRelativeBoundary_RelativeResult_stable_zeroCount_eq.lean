-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeResult.stable_zeroCount_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:28:48.222297+00:00
-- url     : https://prove2.me/submissions/b8396858-1ff9-4f27-87d4-09483ab0d268

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Theorems.hex_fc.hex_8a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeResult_lower_zeroCount_eq_endpointRefinedCount
import Theorems.hex_bc.hex_18.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeResult_upper_zeroCount_eq_endpointRefinedCount
import Theorems.hex_cb.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_Result_lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
import Theorems.hex_59.hex_67.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerEndpointRefinedCount_eq_upperEndpointRefinedCount


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericPerturbation
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGlobalCancellation
open EquivariantPrismSubdivisionMargin
open EquivariantPrismHorizontalEndpointIdentification
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
set_option maxHeartbeats 0
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
namespace RelativeResult
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (m : Real) (R : RelativeResult hp N L H m) :
    R.lower.zeroCount = R.upper.zeroCount := by
  rw [R.lower_zeroCount_eq_endpointRefinedCount hp N L H m,
    R.upper_zeroCount_eq_endpointRefinedCount hp N L H m]
  exact EquivariantPrismHorizontalEndpointIdentification.Result.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
    hp N L H m R.prism
end RelativeResult
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
