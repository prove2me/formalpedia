-- Prove2me | Theorems.hex_48.hex_71.Thm_NRR_FiniteMultivariateGenericPerturbation_exists_common_eval_ne_zero
-- name    : NRR.FiniteMultivariateGenericPerturbation.exists_common_eval_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:00:35.753097+00:00
-- url     : https://prove2.me/theorems/4871a6fd-21c9-4114-aef6-06b8b77e9e23
-- title:
--   Finite Multivariate Generic Perturbation: exists common eval ne zero
-- statement:
--   A finite family of nonzero real multivariate polynomials has one common nonvanishing
--   assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L41-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L41-L54

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]

theorem NRR.FiniteMultivariateGenericPerturbation.exists_common_eval_ne_zero
    (P : I → MvPolynomial J Real) (hP : ∀ i, P i ≠ 0) :
    ∃ b : J → Real, ∀ i, MvPolynomial.eval b (P i) ≠ 0 := by sorry
