-- Prove2me | Theorems.hex_2a.hex_8d.Thm_UnitaryProducts_walkLogDenom_halfAngle
-- name    : UnitaryProducts.walkLogDenom_halfAngle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:05.591039+00:00
-- url     : https://prove2.me/theorems/2a8d4ad4-1183-5e52-96ee-4b7956480368
-- title:
--   Unitary Products: walk Log Denom half Angle
-- statement:
--   $1 - 2u(1-u)(1 - \cos(w/2)) = \cos^2(w/4) + \sin^2(w/4)(2u-1)^2$. The left side is the paper's
--   $r_u^2 = 1 - 4u(1-u)\sin^2(w/4)$, the bound on $\|Z_u\|^{-2}$ in the proof of Lemma A.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L703-L707
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L703-L707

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

theorem UnitaryProducts.walkLogDenom_halfAngle (w t : ℝ) :
    1 - 2 * t * (1 - t) * (1 - Real.cos (w / 2)) =
      Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * (2 * t - 1) ^ 2 := by sorry
