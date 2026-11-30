-- Prove2me | Theorems.hex_16.hex_5f.Thm_DirichletTransform_differentiable_regCarlsonR
-- name    : DirichletTransform.differentiable_regCarlsonR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:43.700363+00:00
-- url     : https://prove2.me/theorems/165fb88c-1bbe-5afd-8a35-09bff2a0ae3e
-- title:
--   Dirichlet Transform: differentiable reg Carlson R
-- statement:
--   For fixed degree and Carlson variables, the regularized Carlson polynomial is entire in
--   the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L40-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L40-L42

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.differentiable_regCarlsonR (n : ℕ) (z : ι → ℂ) :
    Differentiable ℂ (regCarlsonR n z) := by sorry
