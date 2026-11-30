-- Prove2me | Theorems.hex_0c.hex_c3.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_one_bd
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.one_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:30:48.048235+00:00
-- url     : https://prove2.me/theorems/0cc31858-27ba-4ad9-965b-18679802d9db
-- title:
--   Character Sum Pairs: one bd
-- statement:
--   The Character Sum Pairs construction uses the one bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L240-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L240-L252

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

theorem UpperTheory.Zero.LLC.CharacterSumPairs.one_bd (g n : ℕ) (hg : 2 ≤ g) (hn : 0 < n) : n * bd g n + 1 < g ^ n := by sorry
