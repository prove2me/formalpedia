-- Prove2me | Theorems.hex_0d.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_char_eq_one_of_near_a3a3f6253f67
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_char_eq_one_of_near_a3a3f6253f67
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:20:18.726413+00:00
-- url     : https://prove2.me/theorems/0df67784-7f52-52b6-9521-cd21135f5e07
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test char eq one of near a3a3f6253f67: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test char eq one of near a3a3f6253f67
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test char eq one of near a3a3f6253f67 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test char eq one of near a3a3f6253f67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CharEqOneOfNear.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CharEqOneOfNear.lean#L12-L22

import Mathlib
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_8f.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfPowNear
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_char_eq_one_of_near_a3a3f6253f67 {G : Type} [AddCommGroup G] (H : AddSubgroup G) (χ : G → ℂ) (h0 : χ 0 = 1)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hs : ∀ x ∈ H, ‖χ x - 1‖ < 1 / 2) {x : G} (hx : x ∈ H) :
    χ x = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«char_eq_one_of_near» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_char_eq_one_of_near_a3a3f6253f67
