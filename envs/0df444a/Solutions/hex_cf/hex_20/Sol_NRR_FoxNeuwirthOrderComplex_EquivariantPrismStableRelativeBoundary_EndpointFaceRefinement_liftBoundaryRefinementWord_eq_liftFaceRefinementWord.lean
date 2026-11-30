-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftBoundaryRefinementWord_eq_liftFaceRefinementWord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:45.308752+00:00
-- url     : https://prove2.me/submissions/4757acae-50ed-4ae4-8436-0d0d3d2302a5

import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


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
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
theorem _root_.solution
    (n L : Nat) (j : Fin (n + 2))
    (eta : Fin L → Equiv.Perm (Fin (n + 1))) :
    liftBoundaryRefinementWord L j eta = liftFaceRefinementWord n L j eta := by
  cases L with
  | zero => rfl
  | succ L =>
      funext r
      refine Fin.cases ?_ (fun i => ?_) r <;> rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
