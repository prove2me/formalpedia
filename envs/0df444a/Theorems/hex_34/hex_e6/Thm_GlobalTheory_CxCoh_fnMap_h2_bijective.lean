-- Prove2me | Theorems.hex_34.hex_e6.Thm_GlobalTheory_CxCoh_fnMap_h2_bijective
-- name    : GlobalTheory.CxCoh.fnMap_h2_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:15.342182+00:00
-- url     : https://prove2.me/theorems/34e6ba4e-f78e-5901-8904-c3cd91189afa
-- title:
--   Cx Coh: fn Map h2 bijective
-- statement:
--   The Cx Coh construction uses the fn Map h2 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH2Bijective.lean#L8-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH2Bijective.lean#L8-L82

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_86.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH2Bijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh

theorem GlobalTheory.CxCoh.fnMap_h2_bijective (C : Type 1) [Category.{0} C] (K : Cx C) (h11 : K.M1.Ac1) (h12 : K.M1.Ac2)
    (h20 : K.M2.Ac0) (h21 : K.M2.Ac1) (h30 : K.M3.Ac0) : Function.Bijective K.fnMap.h2 := by sorry
