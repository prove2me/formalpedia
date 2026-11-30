-- Prove2me | Theorems.hex_07.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_sum_codimTwoVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.sum_codimTwoVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:25.216906+00:00
-- url     : https://prove2.me/theorems/074747e8-f3c0-5fb4-bd53-894170940e97
-- title:
--   Equivariant Prism Generic Perturbation: sum codim Two Vertex
-- statement:
--   The ordered codimension-two vertex enumeration exhausts all vertices except the two omitted
--   ones.  This sum identity is the bridge from the minor determinant to barycentric avoidance.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L184-L211
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L184-L211

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.sum_codimTwoVertex
    (hp : Nat.Prime p)
    (F : Fin (p + 1) → Real)
    (i j : Fin (p + 1)) (hij : i ≠ j)
    (hi : F i = 0) (hj : F j = 0) :
    ∑ k : Fin (p + 1), F k =
      ∑ c : Fin (p - 1),
        F (codimTwoVertex hp (i, omittedIndex i j hij) c) := by sorry
