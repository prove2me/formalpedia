-- Prove2me | Theorems.hex_41.hex_ee.Thm_GlobalTheory_PDivGroup_toSpanSingleton_constGen_bijective
-- name    : GlobalTheory.PDivGroup.toSpanSingleton_constGen_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T00:38:50.657859+00:00
-- url     : https://prove2.me/theorems/41eee619-97eb-4968-af3a-9096983f184f
-- title:
--   PDiv Group: to Span Singleton const Gen bijective
-- statement:
--   The PDiv Group construction uses the to Span Singleton const Gen bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToSpanSingletonConstGenSurjective.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToSpanSingletonConstGenSurjective.lean#L70-L73

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSpanSingletonConstGenSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
variable (p : ℕ) (O : Type) [CommRing O] [Fact p.Prime]
variable [Nontrivial O]

theorem GlobalTheory.PDivGroup.toSpanSingleton_constGen_bijective
    (hO : ∀ e : O, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ_[p] _ (constGen p O)) := by sorry
