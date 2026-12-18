-- Prove2me | solution 2 for PositivityTheory.RgBcC.rmAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T10:51:02.431718+00:00
-- url     : https://prove2.me/submissions/b526bf7d-36bc-4957-8423-b1a63b3117f8

import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Definitions.hex_25.hex_d2.Def_P2M_RgBcC_ExtLExpand_7be38e40fc73
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
import Definitions.hex_bd.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_RmAnti
import Theorems.hex_0b.hex_e0.Thm_PositivityTheory_RgBcC_Cxd2_atDer
import Theorems.hex_51.hex_eb.Thm_PositivityTheory_RgBcC_Cxd2_atTraceT
import Theorems.hex_73.hex_1a.Thm_PositivityTheory_RgBcC_Cxd2_rmAnti_of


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
theorem _root_.solution : RmAnti := Cxd2.rmAnti_of Cxd2.atTraceT Cxd2.atDer
end PositivityTheory.RgBcC
