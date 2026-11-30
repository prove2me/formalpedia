-- Prove2me | solution 1 for Formalism.L2.Th1.A.divSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:11:41.939445+00:00
-- url     : https://prove2.me/submissions/6bc99734-3e02-47ba-973e-1547ac491ecf

import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_40.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DivisionLogarithm
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Theorems.hex_2d.hex_7e.Thm_Formalism_L2_Th1_A_division_spec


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
theorem _root_.solution : DivSpec.{u, v} := division_spec
end Formalism.L2.Th1.A
