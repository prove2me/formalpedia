-- Prove2me | solution 1 for PI.WGB.gTBranch_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:36:36.347454+00:00
-- url     : https://prove2.me/submissions/b23f2f80-688f-4fed-802f-128b1de4d966

import Definitions.hex_37.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ConstructionA
import Definitions.hex_18.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ConstructionB
import Definitions.hex_89.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ConstructionC
import Definitions.hex_70.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ConstructionD
import Definitions.hex_3d.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_GTBranchOf
import Theorems.hex_b2.hex_76.Thm_PI_WGB_extremalFacts_of
import Theorems.hex_5b.hex_36.Thm_PI_WGB_fixed_line_exists
import Theorems.hex_03.hex_05.Thm_PI_WGB_gTBranch_of_steps
import Theorems.hex_43.hex_1b.Thm_PI_WGB_highest_weight_vector_exists
import Theorems.hex_c0.hex_f3.Thm_PI_WGB_realize_of
import Theorems.hex_6c.hex_48.Thm_PI_WGB_stable_complement_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGB
namespace PI.WGB
theorem _root_.solution (h : PI.HwIrred) : PI.GTBranch :=
  gTBranch_of_steps h (extremalFacts_of h) fixed_line_exists stable_complement_exists highest_weight_vector_exists
    (realize_of h (extremalFacts_of h) fixed_line_exists stable_complement_exists highest_weight_vector_exists)
end PI.WGB
