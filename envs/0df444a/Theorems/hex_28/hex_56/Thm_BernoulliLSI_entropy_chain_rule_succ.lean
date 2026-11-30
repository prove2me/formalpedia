-- Prove2me | Theorems.hex_28.hex_56.Thm_BernoulliLSI_entropy_chain_rule_succ
-- name    : BernoulliLSI.entropy_chain_rule_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:23.489965+00:00
-- url     : https://prove2.me/theorems/2856a2a5-8f05-5bf9-afbd-64086475d50c
-- title:
--   Bernoulli LSI: entropy chain rule succ
-- statement:
--   The Bernoulli LSI construction uses the entropy chain rule succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L591-L613
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L591-L613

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

theorem BernoulliLSI.entropy_chain_rule_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform (n + 1)) f =
    ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) +
    LogSobolev.entropy (bernoulliUniform n) (condMeanLast f) := by sorry
