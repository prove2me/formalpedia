-- Prove2me | Theorems.hex_00.hex_9f.Thm_GaussianPoincare_measurable_rademacherSumShifted
-- name    : GaussianPoincare.measurable_rademacherSumShifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:12.166197+00:00
-- url     : https://prove2.me/theorems/009fd509-e4f4-5ec3-93f6-5f74c23ed6d5
-- title:
--   Gaussian Poincare: measurable rademacher Sum Shifted
-- statement:
--   The shifted sum is measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L951-L955
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L951-L955

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.measurable_rademacherSumShifted (n : ℕ) [NeZero n] (i : Fin n) :
    Measurable (rademacherSumShifted n i) := by sorry
