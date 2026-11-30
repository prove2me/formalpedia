-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:56.929711+00:00
-- url     : https://prove2.me/submissions/2c723c46-7475-4b5f-a75a-36c502cf3686

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Theorems.hex_1b.hex_22.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_coefficientMatrix
import Theorems.hex_55.hex_a2.Thm_ColomboGeneralK2_OddSlidingRootBasis_transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y).det =
      crossGapProduct q A B * (Matrix.vandermonde y).det := by
  calc
    (evalMatrix q A B y).det = (evalMatrix q A B y)ᵀ.det :=
      (Matrix.det_transpose _).symm
    _ = (Matrix.vandermonde y * coefficientMatrix q A B).det := by
      rw [transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix]
    _ = crossGapProduct q A B * (Matrix.vandermonde y).det := by
      rw [Matrix.det_mul, det_coefficientMatrix]
      ring
end ColomboGeneralK2.OddSlidingRootBasis
