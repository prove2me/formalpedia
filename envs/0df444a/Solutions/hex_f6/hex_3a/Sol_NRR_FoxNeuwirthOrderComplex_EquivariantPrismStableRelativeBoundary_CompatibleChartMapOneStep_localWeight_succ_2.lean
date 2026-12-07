-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.localWeight_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:51.057675+00:00
-- url     : https://prove2.me/submissions/3943a398-3852-4eeb-a101-e8f5976d68df

import Definitions.hex_59.hex_42.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopy
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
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
theorem solution {m : Nat} (hp : Nat.Prime (m + 1)) (w : Delta (m + 1)) :
    RelativeSubdivisionOneStepCells.localWeight hp w = w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
