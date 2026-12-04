-- Prove2me | Theorems.hex_01.hex_76.Thm_GlobalTheory_QLog_ValEx_box_mono
-- name    : GlobalTheory.QLog.ValEx.box_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:04:27.727055+00:00
-- url     : https://prove2.me/theorems/017654d2-9552-588e-99f5-f01911d53d3a
-- title:
--   Val Ex: box mono
-- statement:
--   The Val Ex construction uses the box mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs.lean#L68-L69

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_8b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.ValEx
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type} [Fintype σ] [DecidableEq σ]

theorem GlobalTheory.QLog.ValEx.box_mono {n n' : ℕ} (h : n ≤ n') : Finset.Iic (box σ n) ⊆ Finset.Iic (box σ n') := by sorry
