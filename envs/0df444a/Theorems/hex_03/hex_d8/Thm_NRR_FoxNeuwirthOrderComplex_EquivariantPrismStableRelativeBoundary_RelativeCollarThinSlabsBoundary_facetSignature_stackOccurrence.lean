-- Prove2me | Theorems.hex_03.hex_d8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarThinSlabsBoundary_facetSignature_stackOccurrence
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary.facetSignature_stackOccurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:31.032202+00:00
-- url     : https://prove2.me/theorems/03d896d0-7083-565c-ba65-bbb169270157
-- title:
--   Relative Collar Thin Slabs Boundary: facet Signature stack Occurrence
-- statement:
--   Ordered geometric vertices of an embedded occurrence are the rescaled base vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarThinSlabsBoundary.lean#L90-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarThinSlabsBoundary.lean#L90-L97

import Definitions.hex_1f.hex_73.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabs
import Definitions.hex_32.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismBoundary
import Definitions.hex_bd.hex_23.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabsBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary
open ExplicitAffineRelativeCollar
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RelativeCollarMiddlePrism
open RelativeCollarMiddlePrismBoundary
open RelativeCollarMiddlePrismEndpoints
open RelativeCollarThinSlabs
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarThinSlabsBoundary.facetSignature_stackOccurrence
    (hp : Nat.Prime p) (N m : Nat) (hm : 0 < m)
    (r : Fin m) (o : (BaseCells hp N).FacetOccurrence) :
    (StackCells hp N m hm).facetSignature
        (stackOccurrence hp N m hm r o) =
      fun i => slabPoint m hm r ((BaseCells hp N).facetSignature o i) := by sorry
