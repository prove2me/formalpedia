-- Prove2me | Theorems.hex_10.hex_de.Thm_DirichletTransform_regCarlsonDirichletAverage_eq_average_circleIntegral
-- name    : DirichletTransform.regCarlsonDirichletAverage_eq_average_circleIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:46.648247+00:00
-- url     : https://prove2.me/theorems/10de0f1e-501a-5bc3-ae4d-350f4808b0d8
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average eq average circle Integral
-- statement:
--   Circle form of the first step in Carlson's Representation 5.11-2: average Cauchy's
--   formula over the simplex, before applying Fubini to interchange the two integrals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L157-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L157-L172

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

theorem DirichletTransform.regCarlsonDirichletAverage_eq_average_circleIntegral
    {b : ι → ℂ} (z : ι → ℂ) {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R))
    (hz : ∀ u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι → carlsonAffineForm z u ∈ ball c R) :
    regCarlsonDirichletAverage b z f =
      (2 * (Real.pi : ℂ) * I)⁻¹ * regDirichletIntegral b
        (fun u ↦ ∮ s in C(c, R), carlsonCauchyKernel 0 z u s * f s) := by sorry
