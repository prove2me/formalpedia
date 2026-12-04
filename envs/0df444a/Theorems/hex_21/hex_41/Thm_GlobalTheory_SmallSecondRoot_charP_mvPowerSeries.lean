-- Prove2me | Theorems.hex_21.hex_41.Thm_GlobalTheory_SmallSecondRoot_charP_mvPowerSeries
-- name    : GlobalTheory.SmallSecondRoot.charP_mvPowerSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:00:06.827119+00:00
-- url     : https://prove2.me/theorems/21412f8d-8fae-5a3c-9c06-16468a0ecf84
-- title:
--   Small Second Root: char P mv Power Series
-- statement:
--   The Small Second Root construction uses the char P mv Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCoboundaryOneCongrFrobenius.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCoboundaryOneCongrFrobenius.lean#L8-L10

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComb
import Definitions.hex_09.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCoboundaryOneCongrFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SmallSecondRoot

theorem GlobalTheory.SmallSecondRoot.charP_mvPowerSeries (σ k : Type) [Field k] (p : ℕ) [CharP k p] :
    CharP (MvPowerSeries σ k) p := by sorry
