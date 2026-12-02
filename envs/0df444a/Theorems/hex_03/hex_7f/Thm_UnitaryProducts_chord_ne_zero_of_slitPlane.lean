-- Prove2me | Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane
-- name    : UnitaryProducts.chord_ne_zero_of_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:45.278153+00:00
-- url     : https://prove2.me/theorems/037fa36c-d755-590e-a32a-01a18603494f
-- title:
--   Unitary Products: chord ne zero of slit Plane
-- statement:
--   For $z$ in the slit plane and $u \in [0, 1]$, $1 + u(z - 1) \ne 0$ (the slit plane is
--   star-shaped about $1$).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L365-L367
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L365-L367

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
open MeasureTheory Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.chord_ne_zero_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 + t • (z - 1) ≠ 0 := by sorry
