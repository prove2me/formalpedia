-- Prove2me | Theorems.hex_1c.hex_47.Thm_DirichletTransform_differentiable_regDirichletMonomialTransform
-- name    : DirichletTransform.differentiable_regDirichletMonomialTransform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:26:57.048588+00:00
-- url     : https://prove2.me/theorems/1c47a4b2-2ac0-424f-851c-e89ab6e013cd
-- title:
--   Dirichlet Transform: differentiable reg Dirichlet Monomial Transform
-- statement:
--   The regularized Dirichlet monomial transform is entire in all Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L171-L179
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L171-L179

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.differentiable_regDirichletMonomialTransform (m : ι → ℕ) :
    Differentiable ℂ (regDirichletMonomialTransform m) := by sorry
