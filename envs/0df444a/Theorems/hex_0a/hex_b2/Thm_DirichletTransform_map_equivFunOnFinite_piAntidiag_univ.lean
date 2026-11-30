-- Prove2me | Theorems.hex_0a.hex_b2.Thm_DirichletTransform_map_equivFunOnFinite_piAntidiag_univ
-- name    : DirichletTransform.map_equivFunOnFinite_piAntidiag_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:29:53.224096+00:00
-- url     : https://prove2.me/theorems/0ab28c79-e766-5c3a-ae23-64e9bfba0bb0
-- title:
--   Dirichlet Transform: map equiv Fun On Finite pi Antidiag univ
-- statement:
--   Reindexing the degree-`n` Finsupp antidiagonal along `Finsupp.equivFunOnFinite`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L191-L205
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L191-L205

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.map_equivFunOnFinite_piAntidiag_univ (n : ℕ) :
    (piAntidiag (univ : Finset ι) n).map
      ⟨Finsupp.equivFunOnFinite.symm, Equiv.injective _⟩ =
      finsuppAntidiag (univ : Finset ι) n := by sorry
