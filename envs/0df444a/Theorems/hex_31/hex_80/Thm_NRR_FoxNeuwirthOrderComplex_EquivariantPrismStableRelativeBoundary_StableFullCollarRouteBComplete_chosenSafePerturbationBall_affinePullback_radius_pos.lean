-- Prove2me | Theorems.hex_31.hex_80.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_chosenSafePerturbationBall_affinePullback_radius_pos
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.chosenSafePerturbationBall_affinePullback_radius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:19:55.867722+00:00
-- url     : https://prove2.me/theorems/31804d5c-d82a-5c37-aefa-a251ef81c73f
-- title:
--   Stable Full Collar Route BComplete: chosen Safe Perturbation Ball affine Pullback radius pos
-- statement:
--   The selected Item 3.2 neighborhood has positive radius.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L95-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L95-L105

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open StableFullCollarRouteBGeometry
open StableFullCollarRouteBFacetGeometry
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.chosenSafePerturbationBall_affinePullback_radius_pos
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    0 < (chosenSafePerturbationBall_affinePullback
      hp F₀ F₁ H A₀ A₁ heps).radius := by sorry
