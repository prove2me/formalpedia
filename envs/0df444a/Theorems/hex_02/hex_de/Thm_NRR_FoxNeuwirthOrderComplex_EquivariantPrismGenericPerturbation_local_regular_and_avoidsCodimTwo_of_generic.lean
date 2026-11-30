-- Prove2me | Theorems.hex_02.hex_de.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_local_regular_and_avoidsCodimTwo_of_generic
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.local_regular_and_avoidsCodimTwo_of_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:20.283016+00:00
-- url     : https://prove2.me/theorems/02de762b-c50a-51b8-bbba-0ac5138df5a0
-- title:
--   Equivariant Prism Generic Perturbation: local regular and avoids Codim Two of generic
-- statement:
--   Combined polynomial nonvanishing gives the two combinatorial general-position conditions on
--   every local refined prism simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L259-L269
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L259-L269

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.local_regular_and_avoidsCodimTwo_of_generic
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    (hgeneric : ∀ i : GenericityIndex hp N L,
      MvPolynomial.eval a (genericityPolynomial hp N L i) ≠ 0)
    (q : PrismCell hp N L) :
    AffinePositiveRayBoundary.VertexMap.FacetRegular hp (localVertexMap hp N L a q) ∧
      AffinePositiveRayBoundary.VertexMap.AvoidsCodimTwoDeviationZero hp (localVertexMap hp N L a q) := by sorry
