-- Prove2me | Theorems.hex_42.hex_1d.Thm_RademacherApprox_rademacher_variance_one
-- name    : RademacherApprox.rademacher_variance_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:57.431787+00:00
-- url     : https://prove2.me/theorems/421d2bc5-6319-5812-981f-989d9348af30
-- title:
--   Rademacher Approx: rademacher variance one
-- statement:
--   The variance of a Rademacher random variable is 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L112-L114
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L112-L114

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox

theorem RademacherApprox.rademacher_variance_one : ∫ x, x^2 ∂rademacherMeasure - (∫ x, x ∂rademacherMeasure)^2 = 1 := by sorry
