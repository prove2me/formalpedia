-- Prove2me | Theorems.hex_40.hex_bb.Thm_DirichletTransform_analyticOnNhd_carlsonRPolynomialNumerator_joint
-- name    : DirichletTransform.analyticOnNhd_carlsonRPolynomialNumerator_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:54.281429+00:00
-- url     : https://prove2.me/theorems/40bb1226-29b6-4886-b7ce-3c290bdd0afb
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RPolynomial Numerator joint
-- statement:
--   The Pochhammer numerator is jointly entire in its parameters and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L25-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L25-L42

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonRPolynomialNumerator_joint (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : (ι → ℂ) × (ι → ℂ) =>
      carlsonRPolynomialNumerator n p.1 p.2) Set.univ := by sorry
