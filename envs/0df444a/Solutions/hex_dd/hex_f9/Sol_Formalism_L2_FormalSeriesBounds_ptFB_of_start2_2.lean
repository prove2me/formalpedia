-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ptFB_of_start2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:58:51.525315+00:00
-- url     : https://prove2.me/submissions/696818cb-a75e-4734-8a5f-7cc01799395b

import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_start
import Theorems.hex_94.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_limTy_holds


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
theorem _root_.solution (hS : AllStartFBSt) (hAct : OActTySt) (hStab : HStabFBSt) : PTFBSt :=
  ptFB_of_start hS hAct limTy_holds hStab
end Formalism.L2.FormalSeriesBounds
