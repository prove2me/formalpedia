-- Prove2me | solution 2 for PositivityTheory.RgBcC.fr0Laws_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:32:05.873546+00:00
-- url     : https://prove2.me/submissions/6016b3e4-af3b-47f2-9dde-0c418b2b229a

import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
import Definitions.hex_64.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_EpowMulOfKill
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
import Definitions.hex_30.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_AdjointInv
import Definitions.hex_c2.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_SwapLawsOf
import Theorems.hex_20.hex_70.Thm_PositivityTheory_RgBcC_Cxe_fr0Laws_of
import Theorems.hex_20.hex_70.Thm_PositivityTheory_RgBcC_Cxe_fr0Laws_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
theorem _root_.solution (hR : RmLaws) (hG : GamMul) (hM : MtLaws) (hD : GamDer) : MatrixFrechetDerivativeAtZeroLaws := by
  first
  | exact (PositivityTheory.RgBcC.Cxe.fr0Laws_of hR hG hM hD)
  | (intros; exact (PositivityTheory.RgBcC.Cxe.fr0Laws_of hR hG hM hD))
  | (apply PositivityTheory.RgBcC.Cxe.fr0Laws_of <;> first | assumption | infer_instance)
