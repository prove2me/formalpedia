-- Prove2me | Theorems.hex_42.hex_be.Thm_GlobalTheory_VolBr_encard_mul_le_of_quot_embed
-- name    : GlobalTheory.VolBr.encard_mul_le_of_quot_embed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:45:43.609859+00:00
-- url     : https://prove2.me/theorems/42be6f4d-e82c-528c-a1d9-fc0ac69db9c5
-- title:
--   Vol Br: encard mul le of quot embed
-- statement:
--   The Vol Br construction uses the encard mul le of quot embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardMulLeOfQuotEmbed.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardMulLeOfQuotEmbed.lean#L9-L58

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardMulLeOfQuotEmbed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.encard_mul_le_of_quot_embed : ∀ (G : Type) [AddCommGroup G] (Λ Λ' Λ₀ Λ₀' : AddSubgroup G) (B E : ℝ → Set G)
    (T : G →+ G), IsBallFam Λ B → IsBallFam Λ' E → (∀ u ∈ B 1, T u ∈ E 1) → (∀ u ∈ Λ, T u ∈ Λ₀' → u ∈ Λ₀) →
    (B 1).Finite → (B 1).encard * (E 1 ∩ Λ₀').encard ≤ (B 2 ∩ Λ₀).encard * (E 2).encard := by sorry
