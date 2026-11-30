-- Prove2me | Theorems.hex_3e.hex_a3.Thm_DirichletTransform_integrableOn_carlsonLaplaceKernel
-- name    : DirichletTransform.integrableOn_carlsonLaplaceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:07:28.626595+00:00
-- url     : https://prove2.me/theorems/3ea33449-bdc4-5064-bffd-b74f34a4c916
-- title:
--   Dirichlet Transform: integrable On carlson Laplace Kernel
-- statement:
--   Integrability of the complex-rate Gamma kernel on `(0, ∞)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L114-L131
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L114-L131

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.integrableOn_carlsonLaplaceKernel {a w : ℂ}
    (ha : 0 < a.re) (hw : 0 < w.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w))
      (Set.Ioi (0 : ℝ)) := by sorry
