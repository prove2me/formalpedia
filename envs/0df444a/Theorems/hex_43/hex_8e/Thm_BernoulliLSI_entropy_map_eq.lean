-- Prove2me | Theorems.hex_43.hex_8e.Thm_BernoulliLSI_entropy_map_eq
-- name    : BernoulliLSI.entropy_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:23.355302+00:00
-- url     : https://prove2.me/theorems/438ed657-5227-5354-a64f-e86feb8c6ca5
-- title:
--   Bernoulli LSI: entropy map eq
-- statement:
--   Key lemma: Entropy under pushforward for continuous functions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1576-L1596
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1576-L1596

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

theorem BernoulliLSI.entropy_map_eq {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    LogSobolev.entropy (rademacherLaw n).toMeasure (fun x => (f x)^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (f (rademacherSumProd n x))^2) := by sorry
