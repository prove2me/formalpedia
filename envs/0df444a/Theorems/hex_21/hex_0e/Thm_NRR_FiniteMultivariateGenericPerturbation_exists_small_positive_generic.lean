-- Prove2me | Theorems.hex_21.hex_0e.Thm_NRR_FiniteMultivariateGenericPerturbation_exists_small_positive_generic
-- name    : NRR.FiniteMultivariateGenericPerturbation.exists_small_positive_generic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:35.940357+00:00
-- url     : https://prove2.me/theorems/210e4ba0-e4c9-5e61-a688-54f6d2283818
-- title:
--   Finite Multivariate Generic Perturbation: exists small positive generic
-- statement:
--   Simultaneously avoid a finite family of polynomial degeneracy conditions by an arbitrarily
--   small positive displacement along one common affine line.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L102-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L102-L117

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

theorem NRR.FiniteMultivariateGenericPerturbation.exists_small_positive_generic
    (P : I → MvPolynomial J Real) (hP : ∀ i, P i ≠ 0)
    (a : J → Real) {eps : Real} (heps : 0 < eps) :
    ∃ (b : J → Real) (t : Real),
      0 < t ∧ t < eps ∧
        ∀ i, MvPolynomial.eval (fun j => a j + t * (b j - a j)) (P i) ≠ 0 := by sorry
