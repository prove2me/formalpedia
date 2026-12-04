-- Prove2me | Theorems.hex_16.hex_93.Thm_GlobalTheory_FLam_exists_fixed
-- name    : GlobalTheory.FLam.exists_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:50:01.66348+00:00
-- url     : https://prove2.me/theorems/16931339-0cf1-5e97-a2e5-f95310135f43
-- title:
--   FLam: exists fixed
-- statement:
--   The FLam construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAinfFrameLiftTwistedFrobenius.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAinfFrameLiftTwistedFrobenius.lean#L7-L15

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxStep
import Definitions.hex_ee.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobenius
import Theorems.hex_25.hex_54.Thm_GlobalTheory_FixedPointApproximation_exists_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FLam

theorem GlobalTheory.FLam.exists_fixed {B : Type} [CommRing B] (q : B) [h : IsAdicComplete (Ideal.span {q}) B]
    (σ : B →+* B) (hσ : σ q = q) (w : B) : ∃ c : B, c = -w + q * σ c := by sorry
