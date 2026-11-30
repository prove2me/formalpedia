-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.assignment_avoidsOrigin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:15.174846+00:00
-- url     : https://prove2.me/submissions/351a46d3-dd8d-4814-adaa-0e55e62b2261

import Definitions.hex_59.hex_42.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopy
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Theorems.hex_7c.hex_0c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleChartMapOneStep_affineValue_localVertexMap_assignment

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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
open EndpointFaceRefinement
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
theorem _root_.solution
    (hp : Nat.Prime p) {N : Nat} (K : ChartMap hp N)
    (hK : ChartMap.IsAffine K)
    (q : (Cells hp N).Cell) :
    AvoidsOrigin (localVertexMap hp (Cells hp N) (assignment hp K) q) := by
  intro w
  rw [affineValue_localVertexMap_assignment hp K hK q w]
  exact K.zeroFree _ _
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
