-- Prove2me | solution 1 for Formalism.L2.G.Model.formCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:30.024189+00:00
-- url     : https://prove2.me/submissions/25c712e7-b708-4a90-a7bf-b482b0a4c2e0

import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Theorems.hex_69.hex_a4.Thm_Formalism_L2_G_Model_TS_Top_formCoreSK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
namespace Formalism.L2.G.Model
theorem _root_.solution : FormCore := TS.Top.formCoreSK
end Formalism.L2.G.Model
