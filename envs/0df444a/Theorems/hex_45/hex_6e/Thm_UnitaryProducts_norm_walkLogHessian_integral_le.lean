-- Prove2me | Theorems.hex_45.hex_6e.Thm_UnitaryProducts_norm_walkLogHessian_integral_le
-- name    : UnitaryProducts.norm_walkLogHessian_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:01.254841+00:00
-- url     : https://prove2.me/theorems/456ef87a-68c8-5974-89c2-b9991c091864
-- title:
--   Unitary Products: norm walk Log Hessian integral le
-- statement:
--   Integrating the two resolvent powers separately preserves the sharper coefficients.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L668-L695
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L668-L695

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
open MeasureTheory
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.norm_walkLogHessian_integral_le (V D E : 𝕄) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c ≤ 1)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ‖walkLogResolvent V t‖ ≤
      (Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) :
    ‖∫ t : ℝ in (0 : ℝ)..1,
      walkLogResolvent V t * E * walkLogResolvent V t -
        (2 * t) • (walkLogResolvent V t * D * walkLogResolvent V t * D * walkLogResolvent V t)‖ ≤
      (∫ t : ℝ in (0 : ℝ)..1, ((Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) ^ 2) * ‖E‖ +
      (∫ t : ℝ in (0 : ℝ)..1,
        (2 * t) * ((Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) ^ 3) * ‖D‖ ^ 2 := by sorry
