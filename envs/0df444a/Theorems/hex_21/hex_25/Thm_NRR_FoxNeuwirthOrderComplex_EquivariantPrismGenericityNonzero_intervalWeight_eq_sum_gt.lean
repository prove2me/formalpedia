-- Prove2me | Theorems.hex_21.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_intervalWeight_eq_sum_gt
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.intervalWeight_eq_sum_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:37.59813+00:00
-- url     : https://prove2.me/theorems/2125fd73-bbdf-5809-9765-c72a6a33bd48
-- title:
--   Equivariant Prism Genericity Nonzero: interval Weight eq sum gt
-- statement:
--   The interval coordinate is the sum of all domain coordinates strictly above the staircase
--   cut.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L232-L238
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L232-L238

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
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
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.intervalWeight_eq_sum_gt
    (k : Fin p) (w : StandardSimplex p) :
    intervalWeight k w =
      ∑ j : Fin (p + 1), if k.1 < j.1 then w j else 0 := by sorry
