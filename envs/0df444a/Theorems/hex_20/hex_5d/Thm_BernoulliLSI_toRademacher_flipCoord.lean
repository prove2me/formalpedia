-- Prove2me | Theorems.hex_20.hex_5d.Thm_BernoulliLSI_toRademacher_flipCoord
-- name    : BernoulliLSI.toRademacher_flipCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:14.378235+00:00
-- url     : https://prove2.me/theorems/205dca52-f6d0-5162-8ee4-9227c628c167
-- title:
--   Bernoulli LSI: to Rademacher flip Coord
-- statement:
--   Flipping coordinate j on Bool corresponds to negating coordinate j on Rademacher space
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1270-L1278
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1270-L1278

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
open EfronSteinApp GaussianPoincare

theorem BernoulliLSI.toRademacher_flipCoord {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    toRademacher (flipCoord j ε) = Function.update (toRademacher ε) j (-(toRademacher ε j)) := by sorry
