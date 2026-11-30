-- Prove2me | Theorems.hex_1f.hex_eb.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_affine_pullbackVertexValue_eq_spatial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.affine_pullbackVertexValue_eq_spatial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:06.524665+00:00
-- url     : https://prove2.me/theorems/1feb3979-62f7-54e1-ad69-ee899204c425
-- title:
--   Endpoint Stack Affine Pullback Core: affine pullback Vertex Value eq spatial
-- statement:
--   Interpolating the pulled-back values over a cylinder cell is exactly evaluation of the parent
--   affine map at the spatial barycentric image of the cell point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L52-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L52-L70

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d n : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.affine_pullbackVertexValue_eq_spatial
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d)
    (V : Fin (d + 1) → Fin n → Real)
    (w : Delta (d + 1)) :
    (fun c => ∑ i : Fin (d + 2), w i * pullbackVertexValue d q V i c) =
      fun c => ∑ j : Fin (d + 1), RelativeSubdivisionCylinderCombinatorics.spatialPoint d q w j * V j c := by sorry
