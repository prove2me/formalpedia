-- Prove2me | Theorems.hex_47.hex_06.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_facetOrbitIndicator_occurrence
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.facetOrbitIndicator_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:34.776324+00:00
-- url     : https://prove2.me/theorems/470643c3-7d5a-5e02-8ab3-c87f1bb22bc3
-- title:
--   Relative Subdivision One Step Boundary: facet Orbit Indicator occurrence
-- statement:
--   On every actual global facet occurrence, the characteristic weight is the Kronecker delta of
--   its quotient-facet class.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L147-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L147-L179

import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EquivariantPrismVertexParameters
open RefinedAffineMap
open EquivariantPrismNonhorizontalCancellation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.facetOrbitIndicator_occurrence
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet)
    (o : (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence) :
    facetOrbitIndicator hp N s ((RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature o) =
      if (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = s then 1 else 0 := by sorry
