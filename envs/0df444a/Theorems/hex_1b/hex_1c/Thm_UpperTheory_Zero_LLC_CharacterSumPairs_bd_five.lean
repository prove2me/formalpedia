-- Prove2me | Theorems.hex_1b.hex_1c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_five
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.bd_five
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:26:42.760692+00:00
-- url     : https://prove2.me/theorems/1b1c8037-3cab-4c56-bbef-f12d5d8d4eeb
-- title:
--   Character Sum Pairs: bd five
-- statement:
--   The Character Sum Pairs construction uses the bd five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L84-L84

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

theorem UpperTheory.Zero.LLC.CharacterSumPairs.bd_five (g : ℕ) : bd g 5 = g - 1 := by sorry
