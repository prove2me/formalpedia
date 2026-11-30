-- Prove2me | Theorems.hex_12.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_MixedFaceCase_parameterSplit_measurePreserving
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.parameterSplit_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:44:33.683028+00:00
-- url     : https://prove2.me/theorems/12e20a58-91e7-5178-896c-ad8319c9bd19
-- title:
--   Mixed Face Case: parameter Split measure Preserving
-- statement:
--   The canonical split preserves finite-product Lebesgue measure.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCanonicalCoordinateSplit.lean#L78-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCanonicalCoordinateSplit.lean#L78-L84

import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Set
import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.parameterSplit_measurePreserving
    (κ : MixedFaceCase hp C) :
    MeasurePreserving (κ.parameterSplit hp C) volume volume := by sorry
