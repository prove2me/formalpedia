-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pack_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:34.851267+00:00
-- url     : https://prove2.me/submissions/3124176a-b7b8-442c-af9c-0e947e394f00

import Definitions.hex_2d.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PackOfC
import Definitions.hex_6e.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EigArch
import Definitions.hex_c2.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_GelOfHolds
import Theorems.hex_9b.hex_58.Thm_PositivityTheory_RgBcC_Bridge_bridge
import Theorems.hex_55.hex_c4.Thm_PositivityTheory_RgBcC_wave_existence_speed_multiplicity
import Theorems.hex_70.hex_f0.Thm_PositivityTheory_Rg_BcB_CG_pack_of_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution : Pack := pack_of_C PositivityTheory.RgBcC.wave_existence_speed_multiplicity.1 PositivityTheory.RgBcC.Bridge.bridge
end PositivityTheory.Rg.BcB.CG
