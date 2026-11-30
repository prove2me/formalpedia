-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.facetRegular_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:34.602636+00:00
-- url     : https://prove2.me/submissions/769c2367-3270-47a8-89cc-0bcdea7784e3

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Theorems.hex_91.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_genericityPolynomial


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
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    (hgeneric : ∀ i : GenericityIndex hp N L,
      MvPolynomial.eval a (genericityPolynomial hp N L i) ≠ 0)
    (q : PrismCell hp N L) :
    AffinePositiveRayBoundary.VertexMap.FacetRegular hp (localVertexMap hp N L a q) := by
  intro k
  have h := hgeneric (Sum.inl (q, k))
  rw [eval_genericityPolynomial] at h
  exact h
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
