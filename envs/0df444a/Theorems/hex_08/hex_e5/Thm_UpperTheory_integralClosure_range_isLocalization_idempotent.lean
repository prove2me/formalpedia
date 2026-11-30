-- Prove2me | Theorems.hex_08.hex_e5.Thm_UpperTheory_integralClosure_range_isLocalization_idempotent
-- name    : UpperTheory.integralClosure_range_isLocalization_idempotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:36.405271+00:00
-- url     : https://prove2.me/theorems/08e51a9b-ff35-4261-8ac7-aaf6ffb82958
-- title:
--   Upper Theory: integral Closure range is Localization idempotent
-- statement:
--   The Upper Theory construction uses the integral Closure range is Localization idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IntegralClosureRangeIsLocalizationIdempotent.lean#L14-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IntegralClosureRangeIsLocalizationIdempotent.lean#L14-L86

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IntegralClosureRangeIsLocalizationIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

theorem UpperTheory.integralClosure_range_isLocalization_idempotent :
    ∀ {A B B' C C' : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing C] [CommRing C']
        (a : A →+* B) (jB : B →+* B') (t : C →+* B) (t' : C' →+* B') (mC : C →+* C'),
        Function.Injective t → Function.Injective t' →
        (∀ b, b ∈ t.range ↔ a.IsIntegralElem b) →
        (∀ b, b ∈ t'.range ↔ (jB.comp a).IsIntegralElem b) →
        (∀ c, jB (t c) = t' (mC c)) →
        ∀ (S : Submonoid B), (∀ s ∈ S, IsIdempotentElem s) →
        @IsLocalization B _ S B' _ jB.toAlgebra →
        mC.Flat ∧ Epi (CommRingCat.ofHom mC) := by sorry
