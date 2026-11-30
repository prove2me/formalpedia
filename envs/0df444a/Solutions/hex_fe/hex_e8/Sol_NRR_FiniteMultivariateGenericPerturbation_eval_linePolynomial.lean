-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.eval_linePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:04.737052+00:00
-- url     : https://prove2.me/submissions/a7a0b1a3-686b-4c5f-8411-f37d258a40e9

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath



set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution
    (a b : J → Real) (P : MvPolynomial J Real) (t : Real) :
    Polynomial.eval t (linePolynomial a b P) =
      MvPolynomial.eval (fun j => a j + t * (b j - a j)) P := by
  classical
  apply MvPolynomial.induction_on P
  · intro r
    simp [linePolynomial]
  · intro p q hp hq
    simp only [linePolynomial] at hp hq ⊢
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, hp, hq, MvPolynomial.eval_add]
  · intro p j hp
    simp only [linePolynomial] at hp ⊢
    rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul,
      MvPolynomial.eval₂_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, MvPolynomial.eval_X]
    simp
end NRR.FiniteMultivariateGenericPerturbation
