-- Prove2me | Theorems.hex_10.hex_49.Thm_BernoulliLSI_gradient_term_symmetric
-- name    : BernoulliLSI.gradient_term_symmetric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:38.693231+00:00
-- url     : https://prove2.me/theorems/10496a53-afb9-5e15-b326-3f722d0b3821
-- title:
--   Bernoulli LSI: gradient term symmetric
-- statement:
--   Each coordinate gradient term is symmetric: the average over ε_j of (h(ε) - h(flip_j ε))²
--       equals (h(ε_{-j}, true) - h(ε_{-j}, false))² regardless of which ε_j value we pick
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L422-L424
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L422-L424

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}

theorem BernoulliLSI.gradient_term_symmetric {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ) :
    ∫ ε, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) =
    ∫ ε, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) := by sorry
