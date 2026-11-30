-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed.lower_facetWeight_eq_localIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:41.650508+00:00
-- url     : https://prove2.me/submissions/de136e1e-1d92-4c2e-a786-4446aed698e9

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Theorems.hex_cc.hex_03.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_FoxNeuwirthRelativeAffineCollar_facetWeight_facetClass
import Theorems.hex_87.hex_76.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_unsignedFacetIndex_eq_refinedLocalIndex_primeSmul
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep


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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : EndpointBoundaryFixed hp A₀ A₁ C a)
include B
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed
theorem _root_.solution
    (q : RefinedAffineMap.TopCell hp A₀.toRegularApproximation.level) :
    C.toFoxNeuwirthRelativeAffineCollar.facetWeight hp a (C.lowerFacet q) =
      RefinedAffineMap.localIndex hp A₀.toRegularApproximation.level
        A₀.toRegularApproximation.map q := by
  obtain ⟨o, ho⟩ := Quotient.exists_rep (C.lowerFacet q)
  rw [← ho]
  change C.toFoxNeuwirthRelativeAffineCollar.facetWeight hp a
    (C.cells.facetClass o) = _
  rw [C.toFoxNeuwirthRelativeAffineCollar.facetWeight_facetClass hp a o]
  rcases B.lowerData q o ho with ⟨g, hvertex, haffine⟩
  exact unsignedFacetIndex_eq_refinedLocalIndex_primeSmul hp
    (localVertexMap hp C.cells a o.1) o.2
    A₀.toRegularApproximation.level A₀.toRegularApproximation.map q
    g hvertex haffine
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed
