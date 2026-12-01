-- Prove2me | Theorems.hex_3f.hex_c9.Thm_GreedyUniformity_mixedSpider_absMoment_average_le_sqrt
-- name    : GreedyUniformity.mixedSpider_absMoment_average_le_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:14:14.657133+00:00
-- url     : https://prove2.me/theorems/3fc971ef-7318-5790-93f2-25863051d465
-- title:
--   Greedy Uniformity: mixed Spider abs Moment average le sqrt
-- statement:
--   Finite Cauchy-Schwarz gives E|W| <= sqrt(k).
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L111-L150
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L111-L150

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

theorem GreedyUniformity.mixedSpider_absMoment_average_le_sqrt (k : ℕ) :
    mixedSpiderAbsMomentSum k / (2 ^ k : ℝ) ≤ Real.sqrt (k : ℝ) := by sorry
