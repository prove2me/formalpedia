-- Prove2me | solution 1 for Formalism.L2.Th1.G.intDThmBGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:20.841586+00:00
-- url     : https://prove2.me/submissions/3c5c66ca-3a3e-4bfe-af25-a9bcb49e6432

import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_98.hex_71.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDThmBOf
import Definitions.hex_36.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDBG
import Definitions.hex_f5.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalB
import Theorems.hex_31.hex_17.Thm_Formalism_L2_Th1_G_IntDThmBGauss_of
import Theorems.hex_d2.hex_53.Thm_Formalism_L2_Th1_G_intAtD
import Theorems.hex_b1.hex_ed.Thm_Formalism_L2_Th1_G_shapeCong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
namespace Formalism.L2.Th1.G
theorem _root_.solution : IntDThmBGauss := IntDThmBGauss_of intAtD shapeCong
end Formalism.L2.Th1.G
