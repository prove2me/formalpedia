-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.ptSelf_of_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:11.880278+00:00
-- url     : https://prove2.me/submissions/b07adb84-af76-43ad-bec0-b17d08b10511

import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_c8.hex_78.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimSelf
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Theorems.hex_6d.hex_70.Thm_Formalism_L2_FormalSeriesBounds_ptExSelf_of_start
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_limSelf_holds
import Theorems.hex_f1.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_of_act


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
theorem _root_.solution (hS : AllStartSelfSt) (hAct : OActSelfSt) (hStab : HStabSelfSt) : PTSelfSt :=
  ptSelf_of_act (ptExSelf_of_start hS) hAct limSelf_holds hStab
end Formalism.L2.FormalSeriesBounds
