-- Prove2me | Theorems.hex_21.hex_77.Thm_DirichletTransform_analyticOnNhd_carlsonCauchyKernel
-- name    : DirichletTransform.analyticOnNhd_carlsonCauchyKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:40.073744+00:00
-- url     : https://prove2.me/theorems/2177b37b-d12c-57bb-9b73-aea88c71a7f5
-- title:
--   Dirichlet Transform: analytic On Nhd carlson Cauchy Kernel
-- statement:
--   For a fixed simplex point, Carlson's integer Cauchy kernel is analytic in `s` outside
--   the convex hull of the variables.  Integer powers make this statement branch-independent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L74-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L74-L81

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

theorem DirichletTransform.analyticOnNhd_carlsonCauchyKernel (n : ℕ) (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (carlsonCauchyKernel n z u)
      ((convexHull ℝ (Set.range z))ᶜ) := by sorry
