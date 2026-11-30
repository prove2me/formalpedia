-- Prove2me | Theorems.hex_1a.hex_23.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_fixedSideCell_sum_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.fixedSideCell_sum_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:13.546281+00:00
-- url     : https://prove2.me/theorems/1a23bf43-efab-5550-81d5-eca2518340f3
-- title:
--   Relative Subdivision One Step Boundary: fixed Side Cell sum eq zero
-- statement:
--   For one fixed recursive side cell, the signed side contribution of the refined orbit cycle
--   vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L641-L665
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L641-L665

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.fixedSideCell_sum_eq_zero
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet)
    (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 2)) :
    (∑ c : PrimeOrbitCycle.TopOrbit hp,
      (PrimeOrbitCycle.orbitCycle hp).coefficient c *
        ∑ rho : RefinementWord p N,
          RefinedAffineMap.subdivisionSign N rho *
            ∑ k : Fin p,
              SimplicialChain.faceSign
                  (EquivariantPrismNonhorizontalCancellation.orbitFacetIndex hp k) *
                sideMapWeight hp N s r
                  (EquivariantPrismNonhorizontalCancellation.iteratedFacetMap (p - 2) N
                    (fun x =>
                      (ReferenceAffineOrbitCount.topRepr hp c).realizationContinuousMap
                        (sideDomainCast hp x))
                    (fun i => sideRefinementCast hp (rho i))
                    (EquivariantPrismNonhorizontalCancellation.orbitFacetIndex hp k))) = 0 := by sorry
