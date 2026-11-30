-- Prove2me | Theorems.hex_16.hex_cd.Thm_GlobalTheory_isIntegral_of_isIdempotentElem
-- name    : GlobalTheory.isIntegral_of_isIdempotentElem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:37.430268+00:00
-- url     : https://prove2.me/theorems/16cd904c-15cf-41f3-8edb-e1e9a15a46a5
-- title:
--   Global Theory: is Integral of is Idempotent Elem
-- statement:
--   The Global Theory construction uses the is Integral of is Idempotent Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L29-L33

import Mathlib
import Definitions.hex_66.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureArtinianReducedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial

theorem GlobalTheory.isIntegral_of_isIdempotentElem {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {e : A}
    (he : IsIdempotentElem e) : IsIntegral R e := by sorry
