-- Prove2me | Theorems.hex_07.hex_9f.Thm_GlobalTheory_QLog_Chart_dUnit_ev_of_high
-- name    : GlobalTheory.QLog.Chart.dUnit_ev_of_high
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:58:05.207512+00:00
-- url     : https://prove2.me/theorems/079fc9e1-689d-561b-b591-333214c51f2c
-- title:
--   Chart: d Unit ev of high
-- statement:
--   The Chart construction uses the d Unit ev of high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L53-L62

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_a0.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogEqSumLinearCoefficientsFormExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.PDiv
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable (c : _root_.GlobalTheory.QLog.Chart G d)

theorem GlobalTheory.QLog.Chart.dUnit_ev_of_high (n N : ℕ) (hN : ∀ f : MvPowerSeries (Fin d) O,
    (∀ α : Fin d →₀ ℕ, α.degree < N → coeff α f = 0) → (p : G.A n) ^ n ∣ c.ev n f)
    (f : MvPowerSeries (Fin d) O) (hf : ∀ α : Fin d →₀ ℕ, α.degree < N → coeff α f = 0) :
    dUnit O (c.ev n f) = 0 := by sorry
