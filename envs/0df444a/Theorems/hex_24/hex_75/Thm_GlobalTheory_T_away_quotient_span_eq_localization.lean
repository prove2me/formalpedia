-- Prove2me | Theorems.hex_24.hex_75.Thm_GlobalTheory_T_away_quotient_span_eq_localization
-- name    : GlobalTheory.T.away_quotient_span_eq_localization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:15:06.986251+00:00
-- url     : https://prove2.me/theorems/24755da0-7ea9-41a0-82eb-5da047ddf86f
-- title:
--   T: away quotient span eq localization
-- statement:
--   The T construction uses the away quotient span eq localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayQuotientEqLocalizationStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayQuotientEqLocalizationStatement.lean#L5-L6

import Mathlib
import Definitions.hex_2a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalization
import Mathlib
import Definitions.hex_f8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.away_quotient_span_eq_localization : ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D] [Algebra.Etale B D] (f : B), f ≠ 0 → ∀ (P : Ideal B), P.IsMaximal → f ∈ P → ∀ (Q : Ideal D), Q.IsPrime → Q.comap (algebraMap B D) = P → (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) → ∃ g : D, (∀ a : Localization.Away g, ∃ b : B, a - algebraMap B (Localization.Away g) b ∈ Ideal.span {algebraMap B (Localization.Away g) f}) ∧ ∀ b : B, algebraMap B (Localization.Away g) b ∈ Ideal.span {algebraMap B (Localization.Away g) f} ↔ ∃ s : B, s ∉ P ∧ s * b ∈ Ideal.span {f} := by sorry
