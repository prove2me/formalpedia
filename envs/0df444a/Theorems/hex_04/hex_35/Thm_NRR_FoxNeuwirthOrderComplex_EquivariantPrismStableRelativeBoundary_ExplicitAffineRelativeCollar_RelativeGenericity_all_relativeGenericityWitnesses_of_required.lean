-- Prove2me | Theorems.hex_04.hex_35.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_all_relativeGenericityWitnesses_of_required
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.all_relativeGenericityWitnesses_of_required
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:44.855614+00:00
-- url     : https://prove2.me/theorems/0435f9a9-c35b-561c-9be1-3805fdd48924
-- title:
--   Relative Genericity: all relative Genericity Witnesses of required
-- statement:
--   Geometric witnesses are required only for the nonhorizontal part of the relative genericity
--   family; stable endpoint regularity supplies all horizontal facet witnesses automatically.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L155-L194
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L155-L194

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.all_relativeGenericityWitnesses_of_required
    {F₀ F₁ : EquivariantCoordinateHomotopy.ZeroFreeMap hp}
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀.map)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (D : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (hwitness : ∀ i : RelativeGenericityIndex hp D.cells,
      RequiresMovableGenericityWitness hp D.cells i →
      ∃ move : MovableParameter hp D.cells → Real,
        genericityValue hp D.cells
          (replaceMovable hp D.cells
            (endpointAdjustedAssignment hp D.cells H
              A₀.toRegularApproximation A₁.toRegularApproximation) move) i ≠ 0) :
    ∀ i : RelativeGenericityIndex hp D.cells,
      ∃ move : MovableParameter hp D.cells → Real,
        genericityValue hp D.cells
          (replaceMovable hp D.cells
            (endpointAdjustedAssignment hp D.cells H
              A₀.toRegularApproximation A₁.toRegularApproximation) move) i ≠ 0 := by sorry
