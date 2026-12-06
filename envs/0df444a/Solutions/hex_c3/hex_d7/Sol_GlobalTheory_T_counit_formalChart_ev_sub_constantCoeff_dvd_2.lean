-- Prove2me | solution 2 for GlobalTheory.T.counit_formalChart_ev_sub_constantCoeff_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:43:43.081279+00:00
-- url     : https://prove2.me/submissions/4939c15f-1314-4c88-84a8-b9450872063e

import Mathlib
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitFormalChartEvSubConstantCoeffDvd
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitFormalChartEvSubConstantCoeffDvdStatement
import Theorems.hex_65.hex_ea.Thm_GlobalTheory_FrNil_counit_ev_sub_constantCoeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (F : MvPowerSeries (Fin d) O), (p : O) ∣ Coalgebra.counit (R := O) (c.ev n F) - constantCoeff F := by
  first | exact @GlobalTheory.FrNil.counit_ev_sub_constantCoeff | exact GlobalTheory.FrNil.counit_ev_sub_constantCoeff | (intros; apply GlobalTheory.FrNil.counit_ev_sub_constantCoeff <;> assumption)
end _root_.GlobalTheory.T
