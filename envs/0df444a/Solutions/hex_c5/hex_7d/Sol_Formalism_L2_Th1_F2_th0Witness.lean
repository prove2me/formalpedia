-- Prove2me | solution 1 for Formalism.L2.Th1.F2.th0Witness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:28.897131+00:00
-- url     : https://prove2.me/submissions/de36d8e4-2a3d-42d6-a969-d6fde93b7009

import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
import Definitions.hex_b4.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_BottomNotUniqueHolds
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Theorems.hex_5e.hex_34.Thm_Formalism_L2_Th1_F2_theta_zero_witness_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
namespace Formalism.L2.Th1.F2
theorem _root_.solution : ThetaZeroWitness := theta_zero_witness_holds
end Formalism.L2.Th1.F2
