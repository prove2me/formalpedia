-- Prove2me | Theorems.hex_19.hex_fd.Thm_GreedyUniformity_sqrt_k_div_four_pow_le_order_scale
-- name    : GreedyUniformity.sqrt_k_div_four_pow_le_order_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:04.206155+00:00
-- url     : https://prove2.me/theorems/19fd6936-0572-5bcc-a707-6ed95650bbc7
-- title:
--   Greedy Uniformity: sqrt k div four pow le order scale
-- statement:
--   The Greedy Uniformity construction uses the sqrt k div four pow le order scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L92-L125
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L92-L125

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.sqrt_k_div_four_pow_le_order_scale
    {k : ℕ} (hk : 0 < k) :
    Real.sqrt (k : ℝ) / (4 ^ k : ℝ) ≤
      (4 / Real.sqrt (Real.log 2)) *
        (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
          (mixedSpiderTunedOrder k : ℝ) ^ 2) := by sorry
