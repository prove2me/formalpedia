-- Prove2me | solution 1 for PositivityTheory.RgBcC.rmLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:20:45.820241+00:00
-- url     : https://prove2.me/submissions/ea5bde2c-0eb4-49d1-bfd2-4cff265431f2

import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_2a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_GtCharZero
import Theorems.hex_8e.hex_7e.Thm_P2M_PositivityTheory_RgBcC_Cxc_rmLaws__f941040c4a20

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory.ChartRestriction.TR.Weyl (gtChar alt delta wden interl wsum)
open PositivityTheory PositivityTheory.RgBcC
namespace PositivityTheory.RgBcC
theorem _root_.solution : RmLaws := Cxc.rmLaws'
end PositivityTheory.RgBcC
