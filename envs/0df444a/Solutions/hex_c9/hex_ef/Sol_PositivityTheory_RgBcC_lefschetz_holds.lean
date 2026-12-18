-- Prove2me | solution 1 for PositivityTheory.RgBcC.lefschetz_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:19:48.637407+00:00
-- url     : https://prove2.me/submissions/17728e15-16c9-4645-995b-c8178b79f66d

import Definitions.hex_9e.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefOfKChain
import Definitions.hex_19.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_KChainHolds
import Definitions.hex_e5.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefschetzHolds
import Theorems.hex_0d.hex_49.Thm_PositivityTheory_RgBcC_LfSt_kChain_holds
import Theorems.hex_13.hex_4b.Thm_PositivityTheory_RgBcC_lef_of_kChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
namespace PositivityTheory.RgBcC
theorem _root_.solution : Lef := lef_of_kChain LfSt.kChain_holds
end PositivityTheory.RgBcC
