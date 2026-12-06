-- Prove2me | solution 1 for P2M_Cmp6_untilt__O_aaa3ac97fdd9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:13.032405+00:00
-- url     : https://prove2.me/submissions/4d4ced05-8b19-4354-866c-eda1372995b2

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_EqZeroOfPMulEqZero
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Theorems.hex_19.hex_67.Thm_Cmp6_tiltMap_eq
import Theorems.hex_96.hex_93.Thm_Reformulated_AutPerF_Tilt_untilt_map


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
theorem _root_.solution : PreTilt.untilt (PositivityTheory.LocInh.εO l) = 1 := by
  have h1 : Formalism.Per6.tiltMap l (PositivityTheory.LocInh.εO l) = epsilon l := PositivityTheory.LocInh.tiltMap_tiltInv l _
  have h2 := Reformulated.AutPerF.Tilt.untilt_map (e l).toRingHom (PositivityTheory.LocInh.εO l)
  rw [tiltMap_eq, h1, untilt_epsilon] at h2
  apply (e l).injective
  rw [map_one]
  exact h2.symm
end Cmp6
