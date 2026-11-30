-- Prove2me | Theorems.hex_38.hex_4a.Thm_DirichletTransform_carlsonLCoeff_zero
-- name    : DirichletTransform.carlsonLCoeff_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:43:31.624398+00:00
-- url     : https://prove2.me/theorems/384ae03b-b74c-5054-909e-c8f5afcc8a03
-- title:
--   Dirichlet Transform: carlson LCoeff zero
-- statement:
--   The constant coefficient vanishes for every exponent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L37-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L37-L38

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonLCoeff_zero (t : ℂ) : carlsonLCoeff 0 t = 0 := by sorry
