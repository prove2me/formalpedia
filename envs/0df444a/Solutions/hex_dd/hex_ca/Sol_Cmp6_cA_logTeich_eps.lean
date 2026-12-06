-- Prove2me | solution 1 for Cmp6.cA_logTeich_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:23:00.041477+00:00
-- url     : https://prove2.me/submissions/74e07425-46f1-46b9-b484-f5ae4cd41787

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_EqZeroOfPMulEqZero
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Theorems.hex_58.hex_67.Thm_Cmp6_periodT_congr
import Theorems.hex_6b.hex_17.Thm_Cmp6_cA_logTeich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open _root_.WittVector
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (h0 : PreTilt.untilt (PositivityTheory.LocInh.εO l) = 1) :
    cA l (Reformulated.AutPerF.Acris.logTeich ⟨PositivityTheory.LocInh.εO l, h0⟩) = Formalism.Per6.tA l := by
  have h1 : Formalism.Per6.tiltMap l (PositivityTheory.LocInh.εO l) = epsilon l := PositivityTheory.LocInh.tiltMap_tiltInv l _
  have h : PreTilt.untilt (Formalism.Per6.tiltMap l (PositivityTheory.LocInh.εO l)) = 1 := by
    rw [h1]; exact untilt_epsilon (p := l)
  rw [cA_logTeich l ⟨PositivityTheory.LocInh.εO l, h0⟩ h]
  exact periodT_congr l h (untilt_epsilon (p := l)) h1
end Cmp6
