-- Prove2me | Theorems.hex_1c.hex_1f.Thm_GreedyUniformity_cast_binomialAverageQ_abs_W
-- name    : GreedyUniformity.cast_binomialAverageQ_abs_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:14:24.336757+00:00
-- url     : https://prove2.me/theorems/1c1fad13-cda7-5a24-a655-304ed8229753
-- title:
--   Greedy Uniformity: cast binomial Average Q abs W
-- statement:
--   Casting the rational binomial absolute average agrees with the real
--   normalised absolute-moment sum.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L154-L161
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L154-L161

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.cast_binomialAverageQ_abs_W (k : ℕ) :
    ((binomialAverageQ k (fun j => |mixedSpiderW k j|) : ℚ) : ℝ) =
      mixedSpiderAbsMomentSum k / (2 ^ k : ℝ) := by sorry
