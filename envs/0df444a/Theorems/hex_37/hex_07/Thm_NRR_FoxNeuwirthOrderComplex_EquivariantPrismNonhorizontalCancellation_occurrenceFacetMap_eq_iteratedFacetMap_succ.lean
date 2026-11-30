-- Prove2me | Theorems.hex_37.hex_07.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_occurrenceFacetMap_eq_iteratedFacetMap_succ
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.occurrenceFacetMap_eq_iteratedFacetMap_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:31.566253+00:00
-- url     : https://prove2.me/theorems/370749f5-3b32-537e-b29e-5fcc6e20f355
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: occurrence Facet Map eq iterated Facet Map succ
-- statement:
--   In successor dimension, the concrete occurrence facet is the iterated facet map of the
--   corresponding unrefined staircase prism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1851-L1883
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1851-L1883

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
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
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.occurrenceFacetMap_eq_iteratedFacetMap_succ
    (hp : Nat.Prime (n + 1)) (N L : Nat)
    (base : RefinedAffineMap.TopCell hp N) (k : Fin (n + 1))
    (rho : Fin L → Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    occurrenceFacetMap hp N L (((base, k), rho), j) =
      iteratedFacetMap n L
        (staircasePrismMap n (RefinedAffineMap.chart hp N base) k)
        rho (facetFaceIndex hp j) := by sorry
