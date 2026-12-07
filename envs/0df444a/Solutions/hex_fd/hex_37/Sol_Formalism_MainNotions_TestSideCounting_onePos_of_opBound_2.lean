-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.onePos_of_opBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:32:58.670009+00:00
-- url     : https://prove2.me/submissions/7d888909-1f0c-44b0-990f-07c763d80481

import Definitions.hex_4a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
import Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
import Definitions.hex_12.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePos
import Theorems.hex_91.hex_1c.Thm_Formalism_MainNotions_TestSideCounting_onePos_of
import Theorems.hex_85.hex_0f.Thm_Formalism_MainNotions_TestSideCounting_restAdj
import Theorems.hex_30.hex_61.Thm_Formalism_MainNotions_TestSideCounting_restRep
import Theorems.hex_e8.hex_0a.Thm_Formalism_MainNotions_TestSideCounting_restRep2
import Theorems.hex_7e.hex_aa.Thm_Formalism_MainNotions_TestSideCounting_restStab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hOB : OpBound) (hT : RestTheta) (hW : RestWt) : OnePos :=
  onePos_of hOB restAdj restStab hT hW restRep restRep2
end Formalism.MainNotions.TestSideCounting
