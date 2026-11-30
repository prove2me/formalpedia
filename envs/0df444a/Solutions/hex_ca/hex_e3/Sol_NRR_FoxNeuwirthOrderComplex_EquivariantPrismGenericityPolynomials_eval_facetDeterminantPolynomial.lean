-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_facetDeterminantPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:27.729402+00:00
-- url     : https://prove2.me/submissions/3acfe09d-a8dc-40c9-ba50-361257f55188

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Theorems.hex_0a.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_map_facetMatrixPolynomial

set_option autoImplicit true
open NRR
open scoped BigOperators
open MvPolynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
open EquivariantPrismVertexParameters
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (k : Fin (p + 1)) :
    MvPolynomial.eval a (facetDeterminantPolynomial hp N L q k) =
      AffinePositiveRayBoundary.VertexMap.facetDeterminant hp
        (localVertexMap hp N L a q) k := by
  change assignmentEvalHom hp N L a
      (Matrix.det (facetMatrixPolynomial hp N L q k)) = _
  rw [RingHom.map_det]
  rw [map_facetMatrixPolynomial]
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
