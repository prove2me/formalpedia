-- Prove2me | Theorems.hex_14.hex_55.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_avoidsCodimTwo_of_minorRegular
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.avoidsCodimTwo_of_minorRegular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:18.942118+00:00
-- url     : https://prove2.me/theorems/145572c3-8b84-5719-a454-40b4ce67651b
-- title:
--   Equivariant Prism Generic Perturbation: avoids Codim Two of minor Regular
-- statement:
--   Nonsingularity of every ordered codimension-two deviation matrix rules out a deviation-zero
--   point on a codimension-two face.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L215-L255
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L215-L255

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.avoidsCodimTwo_of_minorRegular
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L)
    (hminor : CodimTwoMinorRegular hp N L a q) :
    AffinePositiveRayBoundary.VertexMap.AvoidsCodimTwoDeviationZero hp
      (localVertexMap hp N L a q) := by sorry
