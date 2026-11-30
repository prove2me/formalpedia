-- Prove2me | Theorems.hex_11.hex_6c.Thm_DirichletTransform_hasDerivAt_regCarlsonResolvent
-- name    : DirichletTransform.hasDerivAt_regCarlsonResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:24:47.401387+00:00
-- url     : https://prove2.me/theorems/116c6893-01a1-44fa-a32c-72504217aabb
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson Resolvent
-- statement:
--   Carlson 5.11-1 on the native Dirichlet domain, with the derivative identified:
--   the integrated integer resolvent is holomorphic outside the convex hull of its nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L107-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L107-L128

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

theorem DirichletTransform.hasDerivAt_regCarlsonResolvent (n : ℕ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (z : ι → ℂ)
    {s : ℂ} (hs : s ∈ (convexHull ℝ (Set.range z))ᶜ) :
    HasDerivAt (regCarlsonResolvent n b z)
      (-((n : ℂ) + 1) * regCarlsonResolvent (n + 1) b z s) s := by sorry
