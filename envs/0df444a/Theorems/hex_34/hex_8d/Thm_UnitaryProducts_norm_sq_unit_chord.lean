-- Prove2me | Theorems.hex_34.hex_8d.Thm_UnitaryProducts_norm_sq_unit_chord
-- name    : UnitaryProducts.norm_sq_unit_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:05.415689+00:00
-- url     : https://prove2.me/theorems/348ded70-d32f-5b4a-bfbb-253b6820f9ec
-- title:
--   Unitary Products: norm sq unit chord
-- statement:
--   Squared distance from zero along a unit-circle chord.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L264-L272
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L264-L272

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
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.norm_sq_unit_chord (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    ‖1 + t • (z - 1)‖ ^ 2 = 1 - 2 * t * (1 - t) * (1 - z.re) := by sorry
