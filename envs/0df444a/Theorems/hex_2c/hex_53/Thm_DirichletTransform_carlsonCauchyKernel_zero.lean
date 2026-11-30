-- Prove2me | Theorems.hex_2c.hex_53.Thm_DirichletTransform_carlsonCauchyKernel_zero
-- name    : DirichletTransform.carlsonCauchyKernel_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:45.162053+00:00
-- url     : https://prove2.me/theorems/2c5300f7-727f-4f77-b9b3-2d2240c09014
-- title:
--   Dirichlet Transform: carlson Cauchy Kernel zero
-- statement:
--   The first Cauchy kernel is the usual reciprocal kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L141-L143
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L141-L143

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonCauchyKernel_zero (z : ι → ℂ) (u : ι → ℝ) (s : ℂ) :
    carlsonCauchyKernel 0 z u s = (s - carlsonAffineForm z u)⁻¹ := by sorry
