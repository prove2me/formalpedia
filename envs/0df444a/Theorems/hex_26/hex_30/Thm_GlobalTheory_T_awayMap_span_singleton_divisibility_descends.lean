-- Prove2me | Theorems.hex_26.hex_30.Thm_GlobalTheory_T_awayMap_span_singleton_divisibility_descends
-- name    : GlobalTheory.T.awayMap_span_singleton_divisibility_descends
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:14:11.1206+00:00
-- url     : https://prove2.me/theorems/26305308-63a9-4280-b8e9-c1f11a7fc6e8
-- title:
--   T: away Map span singleton divisibility descends
-- statement:
--   The T construction uses the away Map span singleton divisibility descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayMapSpanSingletonDivisibilityDescendsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayMapSpanSingletonDivisibilityDescendsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_83.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescends
import Mathlib
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescendsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.awayMap_span_singleton_divisibility_descends : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] (f g : A), (∀ a : A, algebraMap A C a ∈ Ideal.span {algebraMap A C g} → a ∈ Ideal.span {g}) → ∀ b : Localization.Away f, Localization.awayMap (algebraMap A C) f b ∈ Ideal.span {Localization.awayMap (algebraMap A C) f (algebraMap A (Localization.Away f) g)} → b ∈ Ideal.span {algebraMap A (Localization.Away f) g} := by sorry
