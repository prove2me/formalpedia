-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderTunedL_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:11:11.939462+00:00
-- url     : https://prove2.me/submissions/f8649e46-a426-4e21-8581-a27f5ee5fd5d

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    0 < mixedSpiderTunedL k := by
  exact Nat.sub_pos_of_lt (mixedSpider_nat_lt_two_pow k)
end GreedyUniformity
