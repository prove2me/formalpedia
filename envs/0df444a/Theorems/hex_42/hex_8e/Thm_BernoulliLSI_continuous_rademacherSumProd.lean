-- Prove2me | Theorems.hex_42.hex_8e.Thm_BernoulliLSI_continuous_rademacherSumProd
-- name    : BernoulliLSI.continuous_rademacherSumProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:07.904824+00:00
-- url     : https://prove2.me/theorems/428e05a5-6786-578a-a32b-5feb7e58f13c
-- title:
--   Bernoulli LSI: continuous rademacher Sum Prod
-- statement:
--   rademacherSumProd is continuous since it's a linear combination of coordinate functions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1316-L1322
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1316-L1322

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

theorem BernoulliLSI.continuous_rademacherSumProd (n : ℕ) : Continuous (rademacherSumProd n) := by sorry
