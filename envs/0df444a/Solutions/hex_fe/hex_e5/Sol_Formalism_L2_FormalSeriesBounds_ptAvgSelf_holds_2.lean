-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ptAvgSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:34.663629+00:00
-- url     : https://prove2.me/submissions/dd0b4f78-87da-416f-8115-868409e86402

import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_bc.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTClose
import Theorems.hex_be.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_oActSelf_holds
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_limSelf_holds
import Theorems.hex_a9.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_ptAvgSelf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : PTAvgSelfSt := ptAvgSelf_of OActSelf.oActSelf_holds limSelf_holds
end Formalism.L2.FormalSeriesBounds
