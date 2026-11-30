-- Prove2me | Theorems.hex_1b.hex_d1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_upperFacetOccurrenceVertex_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperFacetOccurrenceVertex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:38.01133+00:00
-- url     : https://prove2.me/theorems/1bd1f673-aba4-5aed-a675-8afc96d9b0d1
-- title:
--   Relative Subdivision One Step Endpoints: upper Facet Occurrence Vertex eq
-- statement:
--   Any representative of a canonical upper quotient facet has the prescribed endpoint geometry,
--   up to one simultaneous prime relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L366-L383
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L366-L383

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperFacetOccurrenceVertex_eq
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp (N + 1))
    (o : (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence)
    (ho : (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = upperFacet hp N q) :
    ∃ g : PrimeSymmetry hp, ∀ i,
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature o i =
        g • upperCylinderPoint (RefinedAffineMap.vertex hp (N + 1) q
          (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by sorry
