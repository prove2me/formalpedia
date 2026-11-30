-- Prove2me | Theorems.hex_44.hex_26.Thm_BernoulliLSI_condMeanLast_eq_condMeanSqrt_sq
-- name    : BernoulliLSI.condMeanLast_eq_condMeanSqrt_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:01.407138+00:00
-- url     : https://prove2.me/theorems/442616b3-15b9-515f-8320-8df49f29eb33
-- title:
--   Bernoulli LSI: cond Mean Last eq cond Mean Sqrt sq
-- statement:
--   Key: condMeanLast h² = (condMeanSqrt h)²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1032-L1037
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1032-L1037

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

theorem BernoulliLSI.condMeanLast_eq_condMeanSqrt_sq {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    condMeanLast (fun ε => (h ε)^2) ε' = (condMeanSqrt h ε')^2 := by sorry
