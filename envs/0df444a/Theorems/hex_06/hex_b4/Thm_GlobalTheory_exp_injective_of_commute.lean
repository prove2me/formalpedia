-- Prove2me | Theorems.hex_06.hex_b4.Thm_GlobalTheory_exp_injective_of_commute
-- name    : GlobalTheory.exp_injective_of_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:17.135081+00:00
-- url     : https://prove2.me/theorems/06b47f12-3884-4cb7-987c-501ba1ccb490
-- title:
--   Global Theory: exp injective of commute
-- statement:
--   The Global Theory construction uses the exp injective of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpInjectiveCommuting.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpInjectiveCommuting.lean#L40-L49

import Mathlib
import Definitions.hex_dd.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset

theorem GlobalTheory.exp_injective_of_commute : ∀ (A : Type) [Ring A] [Algebra ℚ A] (a b : A), Commute a b →
    IsNilpotent a → IsNilpotent b → IsNilpotent.exp a = IsNilpotent.exp b → a = b := by sorry
