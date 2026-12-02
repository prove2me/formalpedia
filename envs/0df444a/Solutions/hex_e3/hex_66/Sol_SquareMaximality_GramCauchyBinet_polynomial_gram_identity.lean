-- Prove2me | solution 1 for SquareMaximality.GramCauchyBinet.polynomial_gram_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:57.689922+00:00
-- url     : https://prove2.me/submissions/0ed58440-f02f-4052-a42c-de63bab114b1

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
namespace SquareMaximality.GramCauchyBinet
theorem _root_.solution
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (1 + (Polynomial.X : R[X]) • (B * Bᵀ).map Polynomial.C) =
      Matrix.det (1 + (Polynomial.X : R[X]) • (Bᵀ * B).map Polynomial.C) := by
  simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.transpose_apply] using
    (Matrix.det_one_add_mul_comm
      ((Polynomial.X : R[X]) • B.map Polynomial.C)
      (Bᵀ.map Polynomial.C))
end SquareMaximality.GramCauchyBinet
