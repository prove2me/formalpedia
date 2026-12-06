-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.farId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:34.3476+00:00
-- url     : https://prove2.me/submissions/c5a7acc0-dd89-4097-a107-3d97a794071c

import Definitions.hex_b1.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarIdOf
import Definitions.hex_21.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarLoc
import Definitions.hex_27.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FzDer
import Definitions.hex_4f.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarId
import Theorems.hex_3e.hex_e0.Thm_PositivityTheory_Rg_Sw_HSt_curveGR
import Theorems.hex_db.hex_c3.Thm_PositivityTheory_Rg_Sw_HSt_farId_of
import Theorems.hex_55.hex_d6.Thm_PositivityTheory_Rg_Sw_HSt_fzDer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : FarId := farId_of curveGR fzDer
end PositivityTheory.Rg.Sw.HSt
