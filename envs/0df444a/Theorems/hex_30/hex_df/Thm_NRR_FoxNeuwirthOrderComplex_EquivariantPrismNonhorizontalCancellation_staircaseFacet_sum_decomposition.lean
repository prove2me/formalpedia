-- Prove2me | Theorems.hex_30.hex_df.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_staircaseFacet_sum_decomposition
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircaseFacet_sum_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:06.298543+00:00
-- url     : https://prove2.me/theorems/30df056a-c072-5323-9ed2-003a450aebd0
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: staircase Facet sum decomposition
-- statement:
--   Sum decomposition induced by the staircase facet partition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1044-L1084
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1044-L1084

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircaseFacet_sum_decomposition
    {M : Type} [AddCommMonoid M]
    (n : Nat) (F : Fin (n + 1) → Fin (n + 2) → M) :
    (∑ k : Fin (n + 1), ∑ j : Fin (n + 2), F k j) =
      F 0 0 +
        (F (Fin.last n) (Fin.last (n + 1)) +
          ((∑ h : Fin n, F (Fin.succ h) (Fin.succ h).castSucc) +
            (∑ h : Fin n, F h.castSucc (Fin.succ h).castSucc)) +
          ∑ r : Fin (n + 1), ∑ h : Fin n,
            if r.1 ≤ h.1 then F (Fin.succ h) r.castSucc
            else F h.castSucc (Fin.succ r)) := by sorry
