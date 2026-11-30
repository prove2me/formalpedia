-- Prove2me | Theorems.hex_27.hex_c5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eq_one_of_pow_near_c65bbd4b1c37
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eq_one_of_pow_near_c65bbd4b1c37
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:09:13.705199+00:00
-- url     : https://prove2.me/theorems/27c52659-9ac4-5f6f-a1f4-f9fbd242ef19
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eq one of pow near c65bbd4b1c37: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eq one of pow near c65bbd4b1c37
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eq one of pow near c65bbd4b1c37 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eq one of pow near c65bbd4b1c37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CharEqOneOfNear.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CharEqOneOfNear.lean#L9-L10

import Mathlib
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_8f.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfPowNear
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Theorems.hex_bc.hex_e8.Thm_UpperTheory_Reformulated_B_EqOneOfPowNear_eq_one_of_pow_near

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eq_one_of_pow_near_c65bbd4b1c37 (z : ℂ) (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1 / 2) : z = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«eq_one_of_pow_near» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eq_one_of_pow_near_c65bbd4b1c37
