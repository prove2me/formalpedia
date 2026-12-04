-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.allStartFB_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:17:20.120385+00:00
-- url     : https://prove2.me/submissions/eb508f01-7140-4507-a725-007a6d82d63b

import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Theorems.hex_73.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_endomorphism_limit_all
import Theorems.hex_d4.hex_85.Thm_Formalism_L2_FormalSeriesBounds_allStart_of_proj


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
theorem _root_.solution (hP : ProjFBSt) : AllStartFBSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p g w hw
  exact allStart_of_proj Y p (hP C V O dd Y d I p (RowTiePE0.endomorphism_limit_all C V O dd Y)) g w hw
end Formalism.L2.FormalSeriesBounds
