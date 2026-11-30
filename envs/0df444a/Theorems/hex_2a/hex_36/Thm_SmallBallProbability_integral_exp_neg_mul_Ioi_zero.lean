-- Prove2me | Theorems.hex_2a.hex_36.Thm_SmallBallProbability_integral_exp_neg_mul_Ioi_zero
-- name    : SmallBallProbability.integral_exp_neg_mul_Ioi_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:07.441492+00:00
-- url     : https://prove2.me/theorems/2a369627-61cf-5419-85fc-6e52c2110672
-- title:
--   Small Ball Probability: integral exp neg mul Ioi zero
-- statement:
--   The integral of exp(-t*x) over [0, ∞) equals 1/t for t > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L38-L45
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L38-L45

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem SmallBallProbability.integral_exp_neg_mul_Ioi_zero (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, exp (-t * x) = 1 / t := by sorry
