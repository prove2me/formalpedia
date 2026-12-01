-- Prove2me | Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow
-- name    : GreedyUniformity.mixedSpider_nat_lt_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:28.865165+00:00
-- url     : https://prove2.me/theorems/2d26ce94-3f2b-59f7-917e-12f3ba1592e1
-- title:
--   Greedy Uniformity: mixed Spider nat lt two pow
-- statement:
--   Elementary growth fact needed to cast the tuned natural-number subtraction.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L26-L32
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L26-L32

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_nat_lt_two_pow (k : ℕ) : k < 2 ^ k := by sorry
