-- Prove2me | Theorems.hex_24.hex_f5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyBoundary_upperFacetVertex_eq_patchedHomotopySample
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.upperFacetVertex_eq_patchedHomotopySample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:49.771773+00:00
-- url     : https://prove2.me/theorems/24f53ede-9dfa-52c8-8d23-3aadf651acca
-- title:
--   Stable Patched Homotopy Boundary: upper Facet Vertex eq patched Homotopy Sample
-- statement:
--   On every upper external endpoint-facet vertex, the exact stored boundary value is also the
--   actual value of the continuous patched homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L328-L383
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L328-L383

import Definitions.hex_d3.hex_bc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableEndpointBridges
import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableCollarRelativeSubdivisionExact
open StableEndpointBridges
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.upperFacetVertex_eq_patchedHomotopySample
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (q : TopCell hp A₁.toRegularApproximation.level)
    (o : C.cells.FacetOccurrence)
    (ho : C.cells.facetClass o = C.upperFacet q)
    (i : Fin p) :
    facetValue
        (localVertexMap hp C.cells
          (patchedBoundaryAssignment hp C.cells F₀ F₁ H A₀ A₁) o.1)
        o.2 i =
      (stablePatchedHomotopy hp F₀ F₁ H A₀ A₁).map
        (EquivariantPrismVertexParameters.CylinderPoint.toProd (C.cells.facetSignature o i)) := by sorry
