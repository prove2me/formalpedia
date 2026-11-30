-- Prove2me | Theorems.hex_13.hex_9e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_MixedFaceCase_vectorParameter_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.vectorParameter_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:40.240531+00:00
-- url     : https://prove2.me/theorems/139e3035-aa96-5cf7-ac27-65b80a04a377
-- title:
--   Mixed Face Case: vector Parameter injective
-- statement:
--   The selected vector block consists of pairwise distinct movable orbit
--   parameters.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSelectedVectorBlock.lean#L94-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSelectedVectorBlock.lean#L94-L104

import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.vectorParameter_injective
    (κ : MixedFaceCase hp C) :
    Function.Injective (κ.vectorParameter hp C) := by sorry
