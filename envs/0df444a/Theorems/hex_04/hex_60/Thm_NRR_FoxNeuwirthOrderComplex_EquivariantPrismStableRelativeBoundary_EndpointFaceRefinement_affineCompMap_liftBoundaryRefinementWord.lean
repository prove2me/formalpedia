-- Prove2me | Theorems.hex_04.hex_60.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointFaceRefinement_affineCompMap_liftBoundaryRefinementWord
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.affineCompMap_liftBoundaryRefinementWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:36.640254+00:00
-- url     : https://prove2.me/theorems/046032d6-93af-5813-bfcb-623800537eb9
-- title:
--   Endpoint Face Refinement: affine Comp Map lift Boundary Refinement Word
-- statement:
--   A lifted endpoint refinement realizes the requested refined boundary face.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L251-L259
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L251-L259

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.affineCompMap_liftBoundaryRefinementWord
    (n L : Nat) (j : Fin (n + 2))
    (eta : Fin L → Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    affineCompMap (n + 1) L (liftBoundaryRefinementWord L j eta)
        (cofacePoint n (endpointOmittedPrime L j) x) =
      cofacePoint n j (affineCompMap n L eta x) := by sorry
