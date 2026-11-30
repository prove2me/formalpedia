-- Prove2me | solution 1 for Formalism.L2.Th1.A.bridgeLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:07.141329+00:00
-- url     : https://prove2.me/submissions/cd029eb9-97fa-4025-859b-37495e13cc46

import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ab.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_TwoTorsionIntegral
import Definitions.hex_ec.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_BridgeJ
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Theorems.hex_24.hex_d7.Thm_Formalism_L2_Th1_A_bridgeLaw_of
import Theorems.hex_f2.hex_58.Thm_Formalism_L2_Th1_A_coeffMem
import Theorems.hex_9c.hex_f0.Thm_Formalism_L2_Th1_A_fglLog
import Theorems.hex_2b.hex_fd.Thm_Formalism_L2_Th1_A_halfLog
import Theorems.hex_d6.hex_f3.Thm_Formalism_L2_Th1_A_halfSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
namespace Formalism.L2.Th1.A
theorem _root_.solution : BridgeLaw := bridgeLaw_of coeffMem fglLog halfSpec halfLog
end Formalism.L2.Th1.A
