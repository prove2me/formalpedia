-- Prove2me | Theorems.hex_3c.hex_91.Thm_GlobalTheory_card_le_prod_of_separated_levels
-- name    : GlobalTheory.card_le_prod_of_separated_levels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:35.0436+00:00
-- url     : https://prove2.me/theorems/3c918c33-6d13-4b0c-b832-37407c2f545a
-- title:
--   Global Theory: card le prod of separated levels
-- statement:
--   The Global Theory construction uses the card le prod of separated levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAndNcardLeProdOfLevels.lean#L7-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAndNcardLeProdOfLevels.lean#L7-L91

import Mathlib
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.card_le_prod_of_separated_levels {α β : Type} (S : Set α) (lv : β → ℕ)
    (r : β → α → α → Prop) (B : β → ℝ) (hr : ∀ b, Equivalence (r b)) (s : Finset β) :
    (∀ b ∈ s, ∀ T : Finset α, (↑T : Set α) ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, ∀ b' ∈ s, lv b' < lv b → r b' x y) →
      (∀ x ∈ T, ∀ y ∈ T, r b x y → x = y) → (T.card : ℝ) ≤ B b) →
    ∀ T : Finset α, (↑T : Set α) ⊆ S → (∀ x ∈ T, ∀ y ∈ T, (∀ b ∈ s, r b x y) → x = y) →
      (T.card : ℝ) ≤ ∏ b ∈ s, B b := by sorry
