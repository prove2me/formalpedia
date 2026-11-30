-- Prove2me | Theorems.hex_03.hex_52.Thm_GlobalTheory_UltrametricPowerDifference_norm_pow_sub_pow_lt_one
-- name    : GlobalTheory.UltrametricPowerDifference.norm_pow_sub_pow_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:08:59.641775+00:00
-- url     : https://prove2.me/theorems/035200cb-b1b5-4f98-b368-a26e76bca8be
-- title:
--   Ultrametric Power Difference: norm pow sub pow lt one
-- statement:
--   The Ultrametric Power Difference construction uses the norm pow sub pow lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormPowSubPowLtOne.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormPowSubPowLtOne.lean#L5-L18

import Mathlib
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormPowSubPowLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricPowerDifference

theorem GlobalTheory.UltrametricPowerDifference.norm_pow_sub_pow_lt_one {K : Type} [NormedField K] [IsUltrametricDist K] (a b : K)
    (ha : ‖a‖ ≤ (1 : ℝ)) (hb : ‖b‖ ≤ (1 : ℝ)) (hab : ‖a - b‖ < (1 : ℝ)) (n : ℕ) :
    ‖a ^ n - b ^ n‖ < (1 : ℝ) := by sorry
