-- Prove2me | Theorems.hex_0c.hex_cd.Thm_KStar_Cstarloc_mem_perp
-- name    : KStar.Cstarloc.mem_perp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:46.336903+00:00
-- url     : https://prove2.me/theorems/0ccdc4bf-ab5b-5486-9d75-d49c6d41f279
-- title:
--   Cstarloc: mem perp
-- statement:
--   The Cstarloc construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L53-L54

import Mathlib
import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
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

theorem KStar.Cstarloc.mem_perp (h : Sesq R M) (x y : M) : y ∈ perp h x ↔ h y x = 0 := by sorry
