-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ptFB_of_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:58:41.575758+00:00
-- url     : https://prove2.me/submissions/75a73dec-6543-4a6b-b182-f84d32a894a2

import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFBSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Theorems.hex_7c.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_ptAvg_of
import Theorems.hex_90.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_germIAll_holds
import Theorems.hex_42.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of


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
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hEx : PTExFBSt) (hAct : OActTySt) (hLim : LimTySt) (hInd : IndSt) (hStab : HStabFBSt) : PTFBSt :=
  ptFB_of hEx (ptAvg_of hAct hLim hInd) germIAll_holds hStab
end Formalism.L2.FormalSeriesBounds
