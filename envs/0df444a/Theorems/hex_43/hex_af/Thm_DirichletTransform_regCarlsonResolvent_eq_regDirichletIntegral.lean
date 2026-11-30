-- Prove2me | Theorems.hex_43.hex_af.Thm_DirichletTransform_regCarlsonResolvent_eq_regDirichletIntegral
-- name    : DirichletTransform.regCarlsonResolvent_eq_regDirichletIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:17.871655+00:00
-- url     : https://prove2.me/theorems/43af9fc2-4d4d-515f-9620-55e3a590747b
-- title:
--   Dirichlet Transform: reg Carlson Resolvent eq reg Dirichlet Integral
-- statement:
--   The regularized resolvent is the Dirichlet integral of the corresponding pointwise
--   Cauchy kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L58-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L58-L62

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

theorem DirichletTransform.regCarlsonResolvent_eq_regDirichletIntegral
    (n : ℕ) (b z : ι → ℂ) (s : ℂ) :
    regCarlsonResolvent n b z s =
      regDirichletIntegral b (fun u ↦ carlsonCauchyKernel n z u s) := by sorry
