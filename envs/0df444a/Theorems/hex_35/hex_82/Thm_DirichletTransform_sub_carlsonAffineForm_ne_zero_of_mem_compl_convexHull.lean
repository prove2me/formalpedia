-- Prove2me | Theorems.hex_35.hex_82.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull
-- name    : DirichletTransform.sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:23:13.198268+00:00
-- url     : https://prove2.me/theorems/35824486-f762-4f05-bfb0-fa6a22cd57e5
-- title:
--   Dirichlet Transform: sub carlson Affine Form ne zero of mem compl convex Hull
-- statement:
--   The denominator of Carlson's Cauchy kernel does not vanish when `s` lies outside the
--   convex hull of the Carlson variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L66-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L66-L70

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

theorem DirichletTransform.sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull
    (z : ι → ℂ) {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι)
    {s : ℂ} (hs : s ∈ (convexHull ℝ (Set.range z))ᶜ) :
    s - carlsonAffineForm z u ≠ 0 := by sorry
