-- Prove2me | Theorems.hex_09.hex_25.Thm_GlobalTheory_UPel_HT_TateIsoO_card_pow_eq_one
-- name    : GlobalTheory.UPel.HT.TateIsoO.card_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:07.402264+00:00
-- url     : https://prove2.me/theorems/09250d8d-24dc-45cf-83ca-5d85956b3184
-- title:
--   Tate Iso O: card pow eq one
-- statement:
--   The Tate Iso O construction uses the card pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitude.lean#L41-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLTorsionEqPowOfTateSimilitude.lean#L41-L76

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_fe.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLTorsionEqPowOfTateSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory.TateTorsion

theorem GlobalTheory.UPel.HT.TateIsoO.card_pow_eq_one : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (k : Type) [Field k] (Q : Type) [Group Q]
    (act : D.O → Q → Q) (e : ℕ → Q → Q → kˣ → Prop) (I : GlobalTheory.UPel.HT.TateIsoO D k Q act e) (l : ℕ),
    l.Prime → l ≠ p → Nat.card {q : Q // q ^ l = 1} = l ^ (D.m * D.n * Module.finrank ℚ D.F) := by sorry
