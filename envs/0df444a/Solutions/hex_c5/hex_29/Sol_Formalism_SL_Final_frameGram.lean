-- Prove2me | solution 1 for Formalism.SL.Final.frameGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:20:26.838049+00:00
-- url     : https://prove2.me/submissions/5d24f9ff-953f-430b-b4d3-dd42f68a9487

import Definitions.hex_a6.hex_26.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_EichlerEquivalenceHolds
import Mathlib
import Definitions.hex_5d.hex_b5.Def_Formalism_SobolevGaussianKernels_StatementCS
import Definitions.hex_70.hex_65.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_LfProd
import Definitions.hex_b6.hex_71.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_NeighbourhoodHilbertSchmidtHolds
import Definitions.hex_13.hex_c3.Def_Formalism_SobolevGaussianKernels_StatementMV
import Definitions.hex_5a.hex_1c.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_HasDerivAtSphereChartLast
import Definitions.hex_17.hex_a5.Def_Formalism_SobolevGaussianKernels_StatementNC
import Definitions.hex_49.hex_2e.Def_Formalism_SobolevGaussianKernels_KernelBoundRel
import Theorems.hex_82.hex_f3.Thm_Formalism_SL_P_frame_gram_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.SL Formalism.SL.Final
namespace Formalism.SL.Final
theorem _root_.solution : Formalism.SL.FU.FrameGram := Formalism.SL.P.frame_gram_holds
end Formalism.SL.Final
