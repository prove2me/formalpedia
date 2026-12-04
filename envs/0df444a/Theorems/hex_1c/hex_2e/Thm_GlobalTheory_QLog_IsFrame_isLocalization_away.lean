-- Prove2me | Theorems.hex_1c.hex_2e.Thm_GlobalTheory_QLog_IsFrame_isLocalization_away
-- name    : GlobalTheory.QLog.IsFrame.isLocalization_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:58:24.699609+00:00
-- url     : https://prove2.me/theorems/1c2e7609-c130-5866-97fb-93757ee9a9d7
-- title:
--   Is Frame: is Localization away
-- statement:
--   The Is Frame construction uses the is Localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizationAway.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizationAway.lean#L6-L17

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAway
import Theorems.hex_86.hex_63.Thm_Reformulated_AutPerF_BdR_isLocalization_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog

theorem GlobalTheory.QLog.IsFrame.isLocalization_away {p : ℕ} {B O Q : Type} [CommRing B] [CommRing Q] [CommRing O]
    [Algebra B Q] {θ : B →+* O} (h : IsFrame p Q θ) : IsLocalization.Away (p : B) Q := by sorry
