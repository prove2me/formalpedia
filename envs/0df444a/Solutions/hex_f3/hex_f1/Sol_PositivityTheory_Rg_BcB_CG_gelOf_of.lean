-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.gelOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:40:09.944673+00:00
-- url     : https://prove2.me/submissions/d99c484f-3385-4cf8-82ea-10a838e47c6c

import Definitions.hex_c5.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_SmoothOfHolds
import Definitions.hex_85.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_GelOf
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_2d.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PackOfC
import Theorems.hex_bc.hex_5a.Thm_PositivityTheory_Rg_BcB_CG_compatFub
import Theorems.hex_b9.hex_bd.Thm_PositivityTheory_Rg_BcB_CG_gelOf
import Theorems.hex_da.hex_31.Thm_PositivityTheory_Rg_BcB_CG_tensTest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (hW : WaveEx) : GelOf := gelOf hW compatFub tensTest
end PositivityTheory.Rg.BcB.CG
