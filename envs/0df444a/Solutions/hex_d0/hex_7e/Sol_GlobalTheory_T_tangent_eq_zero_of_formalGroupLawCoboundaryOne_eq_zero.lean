-- Prove2me | solution 1 for GlobalTheory.T.tangent_eq_zero_of_formalGroupLawCoboundaryOne_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:23.670369+00:00
-- url     : https://prove2.me/submissions/46ba5755-b8fd-47a0-b875-85444f7d200f

import Mathlib
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Theorems.hex_60.hex_2c.Thm_GlobalTheory_QLog_Chart_isLie_zero_of_cob1_eq_zero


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (f : MvPowerSeries (Fin d) C), constantCoeff f = 0 → cob1 (up C c.μ) f = 0 → c.IsLie f 0 := by
  first | exact @GlobalTheory.QLog.Chart.isLie_zero_of_cob1_eq_zero | exact GlobalTheory.QLog.Chart.isLie_zero_of_cob1_eq_zero | (intros; apply GlobalTheory.QLog.Chart.isLie_zero_of_cob1_eq_zero <;> assumption)
end _root_.GlobalTheory.T
