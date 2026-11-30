-- Prove2me | Theorems.hex_08.hex_3c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_smallGenericPerturbation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_smallGenericPerturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:57:35.60199+00:00
-- url     : https://prove2.me/theorems/083cb3bd-57bb-5ef9-a5ce-359f8aa569dc
-- title:
--   Route B: exists small Generic Perturbation
-- statement:
--   Step 6 selection theorem.  Full mixed-face bad-set nullity is supplied by
--   Step 5 and is no longer an external hypothesis.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L372-L440
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L372-L440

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_smallGenericPerturbation
    (base : Assignment hp C)
    {eps margin : Real}
    (heps : 0 < eps) (hmargin : 0 < margin)
    (hbaseMargin : LocalAffineCoordinateNormMargin hp C base margin)
    (hfrozenBase : FrozenPositiveSupportRaySafe hp C base)
    (B : SafePerturbationBall hp C base eps margin) :
    Nonempty (SmallGenericPerturbationResult hp C base eps margin) := by sorry
