-- Prove2me | Theorems.hex_1b.hex_92.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_four
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.bd_four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:53.810973+00:00
-- url     : https://prove2.me/theorems/1b92cab2-f9ad-409f-8acc-75a61cc49bec
-- title:
--   Character Sum Pairs: bd four
-- statement:
--   The Character Sum Pairs construction uses the bd four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L83-L83

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs

theorem UpperTheory.Zero.LLC.CharacterSumPairs.bd_four (g : ℕ) : bd g 4 = g ^ 2 - 1 := by sorry
