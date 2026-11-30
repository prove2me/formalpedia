-- Prove2me | Theorems.hex_23.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_horizontalFacet_genericityValue_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.horizontalFacet_genericityValue_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:25.88478+00:00
-- url     : https://prove2.me/theorems/23d6063c-3f56-567a-9095-e1c324a5d83f
-- title:
--   Relative Genericity: horizontal Facet genericity Value ne zero
-- statement:
--   A horizontal local facet of an endpoint-fixed collar has nonzero determinant because it is
--   literally one of the two supplied stable endpoint facets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L100-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L100-L129

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.horizontalFacet_genericityValue_ne_zero
    {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
    {M L : Nat}
    (D : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (a : Assignment hp D.cells)
    (B : HorizontalVertexFixed hp A₀ A₁ D a)
    (q : D.cells.Cell) (k : Fin (p + 1))
    (hhorizontal : D.cells.IsHorizontalFacet (D.cells.facetClass (q, k))) :
    genericityValue hp D.cells a (Sum.inl (q, k)) ≠ 0 := by sorry
