-- Prove2me | Theorems.hex_2e.hex_7d.Thm_DirichletTransform_carlsonRPolynomialNumerator_const
-- name    : DirichletTransform.carlsonRPolynomialNumerator_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:47.072642+00:00
-- url     : https://prove2.me/theorems/2e7da73f-429c-4064-b42c-9c920b3a03af
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator const
-- statement:
--   The Pochhammer numerator of a constant vector of variables is a single Pochhammer
--   symbol, by the multinomial Chu–Vandermonde identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L56-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L56-L67

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPolynomialNumerator_const (n : ℕ) (b : ι → ℂ) (w : ℂ) :
    carlsonRPolynomialNumerator n b (fun _ => w) =
      (ascPochhammer ℂ n).eval (∑ i, b i) * w ^ n := by sorry
