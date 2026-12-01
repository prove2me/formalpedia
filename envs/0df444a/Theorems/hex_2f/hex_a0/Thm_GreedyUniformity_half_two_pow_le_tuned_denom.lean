-- Prove2me | Theorems.hex_2f.hex_a0.Thm_GreedyUniformity_half_two_pow_le_tuned_denom
-- name    : GreedyUniformity.half_two_pow_le_tuned_denom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:25.888355+00:00
-- url     : https://prove2.me/theorems/2fa0dc6f-4ca4-549f-8db3-3a8ca2f9ff7b
-- title:
--   Greedy Uniformity: half two pow le tuned denom
-- statement:
--   In the tuned family every relevant denominator is at least half of 2^k.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L28-L37
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L28-L37

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.half_two_pow_le_tuned_denom
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    (2 ^ k : ℚ) / 2 ≤
      mixedSpiderA k + mixedSpiderW k j := by sorry
