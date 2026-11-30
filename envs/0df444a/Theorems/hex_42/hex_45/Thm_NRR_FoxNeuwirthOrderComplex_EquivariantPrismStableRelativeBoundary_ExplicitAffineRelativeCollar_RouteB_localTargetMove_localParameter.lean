-- Prove2me | Theorems.hex_42.hex_45.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_localTargetMove_localParameter
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localTargetMove_localParameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:48.194379+00:00
-- url     : https://prove2.me/theorems/4245980b-2224-5451-a230-b02ecf55de6a
-- title:
--   Route B: local Target Move local Parameter
-- statement:
--   At every movable local scalar site, `localTargetMove` returns the prescribed coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L54-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L54-L70

import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open Polynomials
open RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localTargetMove_localParameter
    (base : Assignment hp C) (q : C.Cell)
    (target : Fin (p + 1) → Fin p → Real)
    (i : Fin (p + 1)) (j : Fin p)
    (hmovable : ¬ IsFrozenParameter hp C (localParameter hp C q i j)) :
    localTargetMove hp C base q target
        ⟨localParameter hp C q i j, hmovable⟩ = target i j := by sorry
