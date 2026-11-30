-- Prove2me | Theorems.hex_0c.hex_9a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_isOpen_allCellsFacetRegular
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.isOpen_allCellsFacetRegular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:32.868245+00:00
-- url     : https://prove2.me/theorems/0c9aa6cc-5232-5f9c-90dd-b901028c0dab
-- title:
--   Route B: is Open all Cells Facet Regular
-- statement:
--   Facet regularity is an open condition in the movable parameter space.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L229-L266
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L229-L266

import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open RelativeGenericity
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.isOpen_allCellsFacetRegular
    (base : Assignment hp C) :
    IsOpen {x : MovableParameterSpace hp C |
      AllCellsFacetRegular hp C base x} := by sorry
