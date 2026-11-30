-- Prove2me | Theorems.hex_33.hex_1c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_two_bd
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.two_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:15.771532+00:00
-- url     : https://prove2.me/theorems/331c5240-c0f2-4977-8209-83a15eea2b06
-- title:
--   Character Sum Pairs: two bd
-- statement:
--   The Character Sum Pairs construction uses the two bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L211-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L211-L238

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

theorem UpperTheory.Zero.LLC.CharacterSumPairs.two_bd (g n : ℕ) (hg : 2 ≤ g) (hn : 0 < n)
    (hex : ¬ ((g = 2 ∧ n = 2) ∨ (g = 3 ∧ n = 2) ∨ (g = 2 ∧ n = 4) ∨ (g = 2 ∧ n = 6))) :
    2 * n * bd g n + 1 < g ^ n := by sorry
