-- Prove2me | Theorems.hex_27.hex_1a.Thm_DirichletTransform_regCarlsonR_add_const
-- name    : DirichletTransform.regCarlsonR_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:19.444137+00:00
-- url     : https://prove2.me/theorems/271a5710-840b-57fe-8c3a-7f682e200ba0
-- title:
--   Dirichlet Transform: reg Carlson R add const
-- statement:
--   Carlson's binomial translation identity on the full parameter space. Gamma
--   regularization removes every exclusion on the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Binomial.lean#L61-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Binomial.lean#L61-L71

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonR_add_const (n : ℕ) (a : ℂ) (z b : ι → ℂ) :
    regCarlsonR n (fun i => z i + a) b =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℂ) * a ^ (n - m) * regCarlsonR m z b := by sorry
