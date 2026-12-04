-- Prove2me | Theorems.hex_36.hex_cd.Thm_GlobalTheory_TauUniq_dvd_tau
-- name    : GlobalTheory.TauUniq.dvd_tau
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:19.632432+00:00
-- url     : https://prove2.me/theorems/36cdfa06-1e90-5181-9873-b2f59f7a4471
-- title:
--   Tau Uniq: dvd tau
-- statement:
--   The Tau Uniq construction uses the dvd tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameInvariantEqZeroOfTauDvd.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameInvariantEqZeroOfTauDvd.lean#L48-L51

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameInvariantEqZeroOfTauDvd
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
open GlobalTheory GlobalTheory.TauUniq
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε)

theorem GlobalTheory.TauUniq.dvd_tau {b : F.B} (h : F.τ ∣ b) : ∃ x, b = F.τ * F.a x := by sorry
