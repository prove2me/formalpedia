-- Prove2me | Theorems.hex_11.hex_7c.Thm_UnitaryProducts_hasDerivWithinAt_walkLogSandwich
-- name    : UnitaryProducts.hasDerivWithinAt_walkLogSandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:02.390818+00:00
-- url     : https://prove2.me/theorems/117c06ea-01d3-59f6-b926-2ec4bdf809a1
-- title:
--   Unitary Products: has Deriv Within At walk Log Sandwich
-- statement:
--   Differentiating the first resolvent sandwich gives the logarithm Hessian integrand.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L217-L231
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L217-L231

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem UnitaryProducts.hasDerivWithinAt_walkLogSandwich {V D : ℝ → A} {Vd Dd : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V Vd S s)
    (hD : HasDerivWithinAt D Dd S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt
      (fun r ↦ walkLogResolvent (V r) t * D r * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * Dd * walkLogResolvent (V s) t -
        t • (walkLogResolvent (V s) t * Vd * walkLogResolvent (V s) t *
          D s * walkLogResolvent (V s) t +
          walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t *
          Vd * walkLogResolvent (V s) t)) S s := by sorry
