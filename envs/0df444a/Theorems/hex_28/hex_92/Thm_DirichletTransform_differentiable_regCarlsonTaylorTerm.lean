-- Prove2me | Theorems.hex_28.hex_92.Thm_DirichletTransform_differentiable_regCarlsonTaylorTerm
-- name    : DirichletTransform.differentiable_regCarlsonTaylorTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:32.84008+00:00
-- url     : https://prove2.me/theorems/28925a2b-4f14-57d6-a43e-1cb5c03c07cf
-- title:
--   Dirichlet Transform: differentiable reg Carlson Taylor Term
-- statement:
--   Each term of Carlson's Taylor-series construction is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L84-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L84-L88

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.differentiable_regCarlsonTaylorTerm (A : ℂ) (a : ℕ → ℂ) (z : ι → ℂ) (n : ℕ) :
    Differentiable ℂ
      (fun b ↦ a n * regCarlsonR n (fun i ↦ z i - A) b) := by sorry
