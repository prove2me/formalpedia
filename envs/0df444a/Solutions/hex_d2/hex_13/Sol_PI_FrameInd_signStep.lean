-- Prove2me | solution 1 for PI.FrameInd.signStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:13:44.766439+00:00
-- url     : https://prove2.me/submissions/22b1e673-afde-4260-b62d-70f959bbead0

import Definitions.hex_92.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_Counts
import Definitions.hex_69.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_NegativeBound
import Definitions.hex_5f.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_QBuild
import Theorems.hex_08.hex_c8.Thm_PI_FrameInd_signStep_of
import Theorems.hex_52.hex_2c.Thm_PI_FrameInd_CountsW_nonposCount_of
import Theorems.hex_4c.hex_38.Thm_PI_FrameInd_CountsW_positive_count
import Theorems.hex_4d.hex_f5.Thm_PI_FrameInd_negative_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.FrameInd
namespace PI.FrameInd
theorem _root_.solution : SignStep :=
  signStep_of PI.FrameInd.CountsW.positive_count (PI.FrameInd.CountsW.nonposCount_of negative_bound)
end PI.FrameInd
