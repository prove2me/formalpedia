-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.typical_averaging_of_limits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:36.270184+00:00
-- url     : https://prove2.me/submissions/6e6b517e-e986-4579-8be6-c6f6dcf426cd

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_be.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_indSt_holds
import Theorems.hex_7c.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_ptAvg_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hAct : OActTySt) (hLim : LimTySt) : PTAvgFBSt := by
  exact ptAvg_of hAct hLim indSt_holds
end Formalism.L2.FormalSeriesBounds
