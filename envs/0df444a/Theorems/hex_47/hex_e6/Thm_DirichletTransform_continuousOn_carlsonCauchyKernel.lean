-- Prove2me | Theorems.hex_47.hex_e6.Thm_DirichletTransform_continuousOn_carlsonCauchyKernel
-- name    : DirichletTransform.continuousOn_carlsonCauchyKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:05:56.800108+00:00
-- url     : https://prove2.me/theorems/47e62ff8-a4f3-42e2-ac0f-243c4fd768df
-- title:
--   Dirichlet Transform: continuous On carlson Cauchy Kernel
-- statement:
--   Joint continuity of the Cauchy kernel outside the node convex hull and on the simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L84-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L84-L89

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

theorem DirichletTransform.continuousOn_carlsonCauchyKernel (n : ℕ) (z : ι → ℂ) :
    ContinuousOn (fun p : ℂ × (ι → ℝ) => carlsonCauchyKernel n z p.2 p.1)
      ((convexHull ℝ (Set.range z))ᶜ ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
