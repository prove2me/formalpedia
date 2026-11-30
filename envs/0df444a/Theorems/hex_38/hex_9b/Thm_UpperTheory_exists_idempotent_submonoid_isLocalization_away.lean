-- Prove2me | Theorems.hex_38.hex_9b.Thm_UpperTheory_exists_idempotent_submonoid_isLocalization_away
-- name    : UpperTheory.exists_idempotent_submonoid_isLocalization_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:10.543021+00:00
-- url     : https://prove2.me/theorems/389bc2ac-a668-5336-9afd-bec90031ac7d
-- title:
--   Upper Theory: exists idempotent submonoid is Localization away
-- statement:
--   The Upper Theory construction uses the exists idempotent submonoid is Localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIdempotentSubmonoidIsLocalizationAway.lean#L5-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIdempotentSubmonoidIsLocalizationAway.lean#L5-L49

import Mathlib
import Definitions.hex_8b.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIdempotentSubmonoidIsLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

theorem UpperTheory.exists_idempotent_submonoid_isLocalization_away :
    ∀ {R B L B' : Type} [CommRing R] [CommRing B] [CommRing L] [CommRing B'] (e : R), IsIdempotentElem e →
        ∀ (T : Submonoid R), (∀ s ∈ T, IsIdempotentElem s) →
        ∀ [Algebra R B] [IsLocalization.Away e B] [Algebra R L] [IsLocalization T L] [Algebra L B']
          [IsLocalization.Away (algebraMap R L e) B'] (jB : B →+* B'),
        (∀ r, jB (algebraMap R B r) = algebraMap L B' (algebraMap R L r)) →
        ∃ S : Submonoid B, (∀ s ∈ S, IsIdempotentElem s) ∧ @IsLocalization B _ S B' _ jB.toAlgebra := by sorry
