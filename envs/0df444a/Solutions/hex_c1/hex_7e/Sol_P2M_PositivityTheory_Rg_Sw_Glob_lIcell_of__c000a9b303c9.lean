-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_Glob_lIcell_of__c000a9b303c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:39:53.950204+00:00
-- url     : https://prove2.me/submissions/8cca1b17-205e-4bfb-ad36-70b636bb7fe7

import Definitions.hex_dc.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCell
import Definitions.hex_ff.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_UnipotentPartBlockMatrix
import Definitions.hex_f4.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayIn
import Definitions.hex_06.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_EvXTemperate
import Definitions.hex_c4.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LNe
import Definitions.hex_e5.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompAway
import Definitions.hex_43.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellTop
import Theorems.hex_c2.hex_be.Thm_PositivityTheory_Rg_Sw_Glob_awayIn
import Theorems.hex_7a.hex_c8.Thm_PositivityTheory_Rg_Sw_Glob_decompAway
import Theorems.hex_59.hex_e4.Thm_PositivityTheory_Rg_Sw_Glob_lIcell_of
import Theorems.hex_53.hex_5c.Thm_PositivityTheory_Rg_Sw_Glob_lNe
import Theorems.hex_5a.hex_c8.Thm_PositivityTheory_Rg_Sw_Glob_schFP
import Theorems.hex_f3.hex_a5.Thm_PositivityTheory_Rg_Sw_Glob_unipTau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hAw : AwayAct) (hLc : LIcont) (hLl : LIlaw) (hLv : LIvac) : LIcell :=
  lIcell_of hAw decompAway unipTau awayIn schFP lNe hLc hLl hLv
end PositivityTheory.Rg.Sw.Glob
