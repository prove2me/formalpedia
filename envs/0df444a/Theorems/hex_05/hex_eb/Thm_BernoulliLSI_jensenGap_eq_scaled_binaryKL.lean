-- Prove2me | Theorems.hex_05.hex_eb.Thm_BernoulliLSI_jensenGap_eq_scaled_binaryKL
-- name    : BernoulliLSI.jensenGap_eq_scaled_binaryKL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:29.949746+00:00
-- url     : https://prove2.me/theorems/05ebd304-2171-53e1-9200-e129bd1bd4bd
-- title:
--   Bernoulli LSI: jensen Gap eq scaled binary KL
-- statement:
--   jensenGap expressed in terms of binaryKLfromUniform when x + y > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L708-L753
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L708-L753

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

theorem BernoulliLSI.jensenGap_eq_scaled_binaryKL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    jensenGap x y = ((x + y) / 2) * binaryKLfromUniform (x / (x + y)) := by sorry
