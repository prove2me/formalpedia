-- Prove2me | Theorems.hex_44.hex_9e.Thm_GlobalTheory_QLog_FrobQL_frob_congr
-- name    : GlobalTheory.QLog.FrobQL.frob_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:52:17.949882+00:00
-- url     : https://prove2.me/theorems/449e2cd6-f2f4-543e-bf1c-1c27bbd3a5c6
-- title:
--   Frob QL: frob congr
-- statement:
--   The Frob QL construction uses the frob congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogLiftPdivGroupFrame.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogLiftPdivGroupFrame.lean#L45-L62

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubInStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_17.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogLiftPdivGroupFrame
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.FrobQL
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.QLog.FrobQL.frob_congr (p : ℕ) [Fact p.Prime] (t : B →+* B) (ht : ∀ b, (p : B) ∣ t b - b ^ p)
    (hu : ¬IsUnit (p : B)) {τ : Type} (w : MvPowerSeries τ B) (α : τ →₀ ℕ) :
    coeff α (w ^ p - expand p (Fact.out : p.Prime).ne_zero (map t w)) ∈
      Ideal.span {(p : B)} := by sorry
