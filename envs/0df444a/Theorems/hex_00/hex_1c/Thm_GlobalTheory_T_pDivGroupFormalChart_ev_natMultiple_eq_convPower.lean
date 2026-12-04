-- Prove2me | Theorems.hex_00.hex_1c.Thm_GlobalTheory_T_pDivGroupFormalChart_ev_natMultiple_eq_convPower
-- name    : GlobalTheory.T.pDivGroupFormalChart_ev_natMultiple_eq_convPower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:20.403958+00:00
-- url     : https://prove2.me/theorems/001c4fd4-e9f0-5922-bb1d-351d1a4c44ac
-- title:
--   T: p Div Group Formal Chart ev nat Multiple eq conv Power
-- statement:
--   The T construction uses the p Div Group Formal Chart ev nat Multiple eq conv Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupFormalChartEvNatMultipleEqConvPowerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupFormalChartEvNatMultipleEqConvPowerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ed.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPower
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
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

theorem GlobalTheory.T.pDivGroupFormalChart_ev_natMultiple_eq_convPower : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (n k : ℕ) (i : Fin d), c.ev n (nmul c.μ k i) = PDiv.mulBy O (G.A n) k (c.x n i) := by sorry
