-- Prove2me | Theorems.hex_44.hex_7d.Thm_KStar_Cstarloc_restr_apply
-- name    : KStar.Cstarloc.restr_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:48.120654+00:00
-- url     : https://prove2.me/theorems/447d8657-fa45-4fec-9f1d-6dde272ff6fa
-- title:
--   Cstarloc: restr apply
-- statement:
--   The Cstarloc construction uses the restr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L50-L51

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

theorem KStar.Cstarloc.restr_apply (h : Sesq R M) (N : Submodule R M) (x y : N) :
    restr h N x y = h x y := by sorry

attribute [defeq] KStar.Cstarloc.restr_apply
