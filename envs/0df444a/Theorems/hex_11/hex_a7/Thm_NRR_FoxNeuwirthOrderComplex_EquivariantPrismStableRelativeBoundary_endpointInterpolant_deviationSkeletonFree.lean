-- Prove2me | Theorems.hex_11.hex_a7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_endpointInterpolant_deviationSkeletonFree
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.endpointInterpolant_deviationSkeletonFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:36.927971+00:00
-- url     : https://prove2.me/theorems/11a722d9-9a4b-58bf-9f1a-b77ab9e5e71e
-- title:
--   Equivariant Prism Stable Relative Boundary: endpoint Interpolant deviation Skeleton Free
-- statement:
--   Codimension-two avoidance in the prism implies the stronger, sign-independent endpoint
--   skeleton condition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarExistenceAudit.lean#L73-L168
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarExistenceAudit.lean#L73-L168

import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.endpointInterpolant_deviationSkeletonFree
    (hp : Nat.Prime p) (N L : Nat) (s : EndpointSide)
    (a : Assignment hp N L)
    (hcodim : ∀ q : PrismCell hp N L,
      AvoidsCodimTwoDeviationZero hp
        (localVertexMap hp N L a q)) :
    DeviationSkeletonFree hp (N + L)
      (endpointInterpolant hp N L s a) := by sorry
