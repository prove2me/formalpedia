-- Prove2me | Theorems.hex_31.hex_af.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_localParameter_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localParameter_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:52.525396+00:00
-- url     : https://prove2.me/theorems/31af0461-f2df-5f9e-b07e-4756e589a442
-- title:
--   Route B: local Parameter injective
-- statement:
--   The local scalar-orbit parameter map is injective in both the vertex and
--   coordinate indices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSelectedVectorBlock.lean#L34-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSelectedVectorBlock.lean#L34-L60

import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Theorems.hex_e7.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_localParameter_injective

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localParameter_injective
    (q : C.Cell) :
    Function.Injective (fun z : Fin (p + 1) × Fin p =>
      localParameter hp C q z.1 z.2) := by sorry
