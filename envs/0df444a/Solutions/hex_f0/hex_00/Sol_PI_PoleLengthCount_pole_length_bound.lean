-- Prove2me | solution 1 for PI.PoleLengthCount.pole_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:27:27.130638+00:00
-- url     : https://prove2.me/submissions/534b34bd-c529-406f-83f0-9fa226e22b9a

import Definitions.hex_33.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_StepsOf
import Definitions.hex_66.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_BallQuot
import Definitions.hex_81.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PoleLengthBound
import Theorems.hex_52.hex_e0.Thm_PI_PoleLengthCount_pole_ballQuot
import Theorems.hex_eb.hex_ac.Thm_PI_PoleLengthCount_pole_length_bound_of_balls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PoleLengthCount
namespace PI.PoleLengthCount
theorem _root_.solution : PI.LengthPoleInLift := pole_length_bound_of_balls pole_ballQuot
end PI.PoleLengthCount
