-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:42.859244+00:00
-- url     : https://prove2.me/submissions/26555960-f576-4156-b4d3-bd0344e23dc2

import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTop
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Theorems.hex_0a.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_keyRes_holds
import Theorems.hex_0a.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_projFB_of_eig_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution (hE : KeyEigSt) : ProjFBSt := projFB_of_eig_res hE RowTiePKeyRes.keyRes_holds
end Formalism.L2.FormalSeriesBounds.RowTiePKey
