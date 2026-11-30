-- Prove2me | Theorems.hex_0a.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_map_facetMatrixPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.map_facetMatrixPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:59.798715+00:00
-- url     : https://prove2.me/theorems/0a7db804-22c3-508c-b044-873dcb58b0dd
-- title:
--   Equivariant Prism Genericity Polynomials: map facet Matrix Polynomial
-- statement:
--   Evaluation of the polynomial facet matrix is the real facet matrix of the reconstructed local
--   vertex map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L140-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L140-L160

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.map_facetMatrixPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (k : Fin (p + 1)) :
    (assignmentEvalHom hp N L a).mapMatrix
        (facetMatrixPolynomial hp N L q k) =
      AffinePositiveRayBoundary.VertexMap.facetMatrix hp
        (localVertexMap hp N L a q) k := by sorry
