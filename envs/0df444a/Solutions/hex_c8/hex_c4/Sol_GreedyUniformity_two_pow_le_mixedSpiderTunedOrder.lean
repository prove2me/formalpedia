-- Prove2me | solution 1 for GreedyUniformity.two_pow_le_mixedSpiderTunedOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:41:10.117799+00:00
-- url     : https://prove2.me/submissions/1fe44e52-a199-4e5a-ac83-68e60c455624

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    2 ^ k ≤ mixedSpiderTunedOrder k := by
  unfold mixedSpiderTunedOrder
  omega
end GreedyUniformity
