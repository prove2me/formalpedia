-- Prove2me | Theorems.hex_2e.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackGlobalDescent_oneStepLastVertexCompatible_of_pointCompatible
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.oneStepLastVertexCompatible_of_pointCompatible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:31.457399+00:00
-- url     : https://prove2.me/theorems/2e257b6c-c54f-5f3d-ab3e-51fc66eea504
-- title:
--   Endpoint Stack Global Descent: one Step Last Vertex Compatible of point Compatible
-- statement:
--   The geometric point-compatibility theorem implies the value-compatibility theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackGlobalDescent.lean#L110-L118
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackGlobalDescent.lean#L110-L118

import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_56.hex_8d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackGlobalDescent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
noncomputable section
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.oneStepLastVertexCompatible_of_pointCompatible
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hpoint : OneStepLastVertexPointCompatible hp A) :
    OneStepLastVertexCompatible hp A := by sorry
