-- Prove2me | Theorems.hex_3d.hex_df.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_HorizontalVertexFixed_lowerFacetVertexValuePrimeSmul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed.lowerFacetVertexValuePrimeSmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:03.490162+00:00
-- url     : https://prove2.me/theorems/3ddf152d-016f-5abf-8415-e73649ae206c
-- title:
--   Horizontal Vertex Fixed: lower Facet Vertex Value Prime Smul
-- statement:
--   Slotwise lower boundary fixing gives the ordered endpoint values up to the simultaneous prime
--   relabeling carried by the chosen quotient-facet representative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L516-L547
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L516-L547

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : HorizontalVertexFixed hp A₀ A₁ C a)
include B

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed.lowerFacetVertexValuePrimeSmul
    (q : RefinedAffineMap.TopCell hp A₀.toRegularApproximation.level)
    (o : C.cells.FacetOccurrence)
    (ho : C.cells.facetClass o = C.lowerFacet q) :
    ∃ g : PrimeSymmetry hp, ∀ i : Fin p,
      facetValue (localVertexMap hp C.cells a o.1) o.2 i =
        g • RefinedAffineMap.vertexValue hp A₀.toRegularApproximation.level
          A₀.toRegularApproximation.map q (refinedVertexIndex hp i) := by sorry
