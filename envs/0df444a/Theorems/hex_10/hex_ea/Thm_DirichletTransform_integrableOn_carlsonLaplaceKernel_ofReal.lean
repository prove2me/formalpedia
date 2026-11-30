-- Prove2me | Theorems.hex_10.hex_ea.Thm_DirichletTransform_integrableOn_carlsonLaplaceKernel_ofReal
-- name    : DirichletTransform.integrableOn_carlsonLaplaceKernel_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:16.277331+00:00
-- url     : https://prove2.me/theorems/10ea0965-134c-5ff7-9aa8-10c277116f32
-- title:
--   Dirichlet Transform: integrable On carlson Laplace Kernel of Real
-- statement:
--   The integrand of `integral_carlsonLaplaceKernel_ofReal` is integrable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L90-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L90-L100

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

theorem DirichletTransform.integrableOn_carlsonLaplaceKernel_ofReal {a : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (a - 1) * exp (-(r * y))) (Set.Ioi 0) := by sorry
