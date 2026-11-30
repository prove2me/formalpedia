-- Prove2me | Theorems.hex_26.hex_8f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_chosenSafePerturbationBall_affinePullback_closeToBase
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.chosenSafePerturbationBall_affinePullback_closeToBase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:19:56.192402+00:00
-- url     : https://prove2.me/theorems/268fdf90-5f6a-569a-ac68-38aba752bc6e
-- title:
--   Stable Full Collar Route BComplete: chosen Safe Perturbation Ball affine Pullback close To Base
-- statement:
--   Every point in the selected Item 3.2 neighborhood reconstructs an
--   assignment within the required control radius of the Step 4 base assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L109-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L109-L131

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.chosenSafePerturbationBall_affinePullback_closeToBase
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps)
    (x : MovableParameterSpace hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells)
    (hx : x ∈ Metric.ball
      (chosenSafePerturbationBall_affinePullback
        hp F₀ F₁ H A₀ A₁ heps).center
      (chosenSafePerturbationBall_affinePullback
        hp F₀ F₁ H A₀ A₁ heps).radius) :
    AssignmentClose
      (assignmentOfMovableParameters hp
        (baseData hp F₀ F₁ H A₀ A₁).collar.cells
        (baseData hp F₀ F₁ H A₀ A₁).assignment x)
      (baseData hp F₀ F₁ H A₀ A₁).assignment
      (perturbationControlRadius eps
        (baseData hp F₀ F₁ H A₀ A₁).margin) := by sorry
