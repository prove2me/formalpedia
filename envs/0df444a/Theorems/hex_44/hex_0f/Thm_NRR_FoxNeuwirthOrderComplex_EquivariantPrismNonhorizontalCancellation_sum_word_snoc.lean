-- Prove2me | Theorems.hex_44.hex_0f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_sum_word_snoc
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.sum_word_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:48:24.642986+00:00
-- url     : https://prove2.me/theorems/440f8cf9-a0de-57df-a63a-b9f391c827ad
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: sum word snoc
-- statement:
--   Reindex a finite sum over words by their prefix and final letter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L301-L309
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L301-L309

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.sum_word_snoc
    {R A : Type} [AddCommMonoid R] [Fintype A]
    (N : Nat) (f : (Fin (N + 1) → A) → R) :
    (∑ eta : Fin (N + 1) → A, f eta) =
      ∑ rho : Fin N → A, ∑ a : A, f (Fin.snoc rho a) := by sorry
