-- Prove2me | Theorems.hex_38.hex_ee.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointFaceRefinement_liftFacePermutation_eq_lastFaceEquiv
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftFacePermutation_eq_lastFaceEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:50.948713+00:00
-- url     : https://prove2.me/theorems/38ee8877-87f8-5e93-b5cb-a691ff13aef2
-- title:
--   Endpoint Face Refinement: lift Face Permutation eq last Face Equiv
-- statement:
--   The Endpoint Face Refinement construction uses the lift Face Permutation eq last Face Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L123-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L123-L125

import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftFacePermutation_eq_lastFaceEquiv
    (n : Nat) (j : Fin (n + 2)) (pi : Equiv.Perm (Fin (n + 1))) :
    liftFacePermutation n j pi = lastFaceEquiv n (j, pi) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftFacePermutation_eq_lastFaceEquiv
