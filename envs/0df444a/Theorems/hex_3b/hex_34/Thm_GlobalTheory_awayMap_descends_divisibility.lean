-- Prove2me | Theorems.hex_3b.hex_34.Thm_GlobalTheory_awayMap_descends_divisibility
-- name    : GlobalTheory.awayMap_descends_divisibility
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:13:29.74038+00:00
-- url     : https://prove2.me/theorems/3b34bb6e-6011-4b90-a8dd-03932319a267
-- title:
--   Global Theory: away Map descends divisibility
-- statement:
--   The Global Theory construction uses the away Map descends divisibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayMapSpanSingletonDivisibilityDescends.lean#L5-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayMapSpanSingletonDivisibilityDescends.lean#L5-L31

import Mathlib
import Definitions.hex_83.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.awayMap_descends_divisibility : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] (f g : A), (∀ a : A, algebraMap A C a ∈ Ideal.span {algebraMap A C g} → a ∈ Ideal.span {g}) → ∀ b : Localization.Away f, Localization.awayMap (algebraMap A C) f b ∈ Ideal.span {Localization.awayMap (algebraMap A C) f (algebraMap A (Localization.Away f) g)} → b ∈ Ideal.span {algebraMap A (Localization.Away f) g} := by sorry
