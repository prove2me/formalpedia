-- Prove2me | Theorems.hex_2d.hex_4c.Thm_HansonWright_integral_even_power_le_of_hasSubgaussianMGF
-- name    : HansonWright.integral_even_power_le_of_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:51.58645+00:00
-- url     : https://prove2.me/theorems/2d4c81f3-b4f8-5d97-a128-ceac1d7ab040
-- title:
--   Hanson Wright: integral even power le of has Subgaussian MGF
-- statement:
--   Even moment bound obtained from sub-Gaussian MGF control at an arbitrary scale.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L947-L983
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L947-L983

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.integral_even_power_le_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
        exp ((c : ℝ) * s ^ 2 / 2) := by sorry
