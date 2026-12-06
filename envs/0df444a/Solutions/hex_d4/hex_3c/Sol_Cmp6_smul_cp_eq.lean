-- Prove2me | solution 1 for Cmp6.smul_cp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:46.868049+00:00
-- url     : https://prove2.me/submissions/0c72b433-d61d-4524-a029-ca442dfd8056

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Theorems.hex_66.hex_cd.Thm_GroundTheory_PAdicHodge_continuous_galCp
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_68.hex_cf.Thm_Reformulated_AutPerF_padicComplex_smul_coe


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
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (g : GQ l) (y : ℂ_[l]) : g • y = galCp (Formalism.Per6.toBot g) y := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (continuous_const_smul g) (continuous_galCp _)) fun a => ?_
  rw [Reformulated.AutPerF.padicComplex_smul_coe, galCp_coe]
  rfl
end Cmp6
