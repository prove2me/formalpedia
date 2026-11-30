-- Prove2me | Theorems.hex_06.hex_1d.Thm_PositivityTheory_RgBcC_Cxb_Pm_one
-- name    : PositivityTheory.RgBcC.Cxb.Pm_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:18:40.59955+00:00
-- url     : https://prove2.me/theorems/061ddd9d-97c4-5d07-b886-1d83f2abe538
-- title:
--   Cxb: Pm one
-- statement:
--   The Cxb construction uses the Pm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L75-L76

import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Definitions.hex_b8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ToLinSmulOne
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxb
open PositivityTheory.RgBcC
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxb.Pm_one (s : ℂ) : Pm n s 1 = 0 := by sorry
