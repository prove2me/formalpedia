-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.eval_one_linePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:44.220916+00:00
-- url     : https://prove2.me/submissions/16e33a34-92ca-47dc-8737-4c9421cc0d37

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_fe.hex_e8.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_linePolynomial

set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution
    (a b : J → Real) (P : MvPolynomial J Real) :
    Polynomial.eval 1 (linePolynomial a b P) = MvPolynomial.eval b P := by
  rw [eval_linePolynomial]
  apply congrArg (fun x : J → Real => MvPolynomial.eval x P)
  funext j
  ring
end NRR.FiniteMultivariateGenericPerturbation
