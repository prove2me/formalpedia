-- Prove2me | Theorems.hex_1d.hex_2d.Thm_GlobalTheory_T_pDivGroupChart_integral_additive_series_eq_zero
-- name    : GlobalTheory.T.pDivGroupChart_integral_additive_series_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:37:02.363983+00:00
-- url     : https://prove2.me/theorems/1d2d6058-d1a0-5822-852c-456a57f21985
-- title:
--   T: p Div Group Chart integral additive series eq zero
-- statement:
--   The T construction uses the p Div Group Chart integral additive series eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupChartIntegralAdditiveSeriesEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupChartIntegralAdditiveSeriesEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_67.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupChartIntegralAdditiveSeriesEqZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupChartIntegralAdditiveSeriesEqZeroStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pDivGroupChart_integral_additive_series_eq_zero : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (E : Type) [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ s : MvPowerSeries (Fin d) O, cob1 (up E c.μ) (map (algebraMap O E) s) = 0 → s = 0 := by sorry
