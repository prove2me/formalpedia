-- Prove2me | Theorems.hex_39.hex_45.Thm_KStar_Cstarloc_exists_norm_one
-- name    : KStar.Cstarloc.exists_norm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:23.874061+00:00
-- url     : https://prove2.me/theorems/39454916-7bef-4dc4-b6fa-f426588bdd2e
-- title:
--   Cstarloc: exists norm one
-- statement:
--   The Cstarloc construction uses the exists norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/UnitVector.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/UnitVector.lean#L18-L46

import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
import Definitions.hex_2a.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_UnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem KStar.Cstarloc.exists_norm_one [IsLocalRing R] (hR : UnramDatum R) [Module.Free R M] [Nontrivial M]
    (h : Sesq R M) (hh : IsHerm h) (hu : IsUnimod h) : ∃ x, h x x = 1 := by sorry
