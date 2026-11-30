-- Prove2me | Theorems.hex_09.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mixedFaceBadSet_eq_iUnion_threshold
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mixedFaceBadSet_eq_iUnion_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:09.058947+00:00
-- url     : https://prove2.me/theorems/090bc2ca-bdf3-5000-9818-7a636173fd19
-- title:
--   Route B: mixed Face Bad Set eq i Union threshold
-- statement:
--   The complete existential bad set is exhausted by the closed threshold
--   projections.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceBadSetMeasurable.lean#L179-L205
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceBadSetMeasurable.lean#L179-L205

import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_3c.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mixedFaceBadSet_eq_iUnion_threshold
    (base : Assignment hp C) (κ : MixedFaceCase hp C) :
    mixedFaceBadSet hp C base κ =
      ⋃ n : Nat, ⋃ m : Nat, mixedFaceThresholdBadSet hp C base κ n m := by sorry
