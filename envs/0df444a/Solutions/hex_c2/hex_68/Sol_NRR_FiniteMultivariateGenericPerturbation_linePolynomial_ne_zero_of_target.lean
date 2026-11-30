-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.linePolynomial_ne_zero_of_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:52.051833+00:00
-- url     : https://prove2.me/submissions/06dc7851-63e4-43af-a171-21b1d6e449e4

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_e1.hex_58.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_one_linePolynomial
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath


attribute [local simp] NRR.FiniteMultivariateGenericPerturbation.eval_one_linePolynomial

set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution
    (a b : J → Real) (P : MvPolynomial J Real)
    (hb : MvPolynomial.eval b P ≠ 0) :
    linePolynomial a b P ≠ 0 := by
  intro hzero
  have hEval := congrArg (Polynomial.eval 1) hzero
  apply hb
  simpa using hEval
end NRR.FiniteMultivariateGenericPerturbation
