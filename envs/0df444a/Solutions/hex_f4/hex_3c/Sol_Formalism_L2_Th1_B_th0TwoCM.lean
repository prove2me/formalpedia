-- Prove2me | solution 1 for Formalism.L2.Th1.B.th0TwoCM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:46:39.855645+00:00
-- url     : https://prove2.me/submissions/381d1a37-8f73-4e43-bc46-719af32299ca

import Definitions.hex_42.hex_b7.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ThetaZeroTwoComplexMult
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalL
import Theorems.hex_94.hex_d5.Thm_Formalism_L2_Th1_B_LCm_theta_zero_two_complex_mult


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
namespace Formalism.L2.Th1.B
theorem _root_.solution : ThetaZeroTwoCM := LCm.theta_zero_two_complex_mult
end Formalism.L2.Th1.B
