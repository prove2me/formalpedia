-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.deltaCast_pos_of_forall_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:06.93304+00:00
-- url     : https://prove2.me/submissions/a6493c0c-3937-4056-935b-3e6803fcacc9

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
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
theorem _root_.solution {m n : Nat} (e : m = n) (x : Delta m)
    (hx : ∀ i, 0 < x i) (j : Fin (n + 1)) :
    0 < deltaCast e x j := by
  subst n
  exact hx j
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
