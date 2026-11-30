-- Prove2me | Theorems.hex_3a.hex_e1.Thm_P2M_PositivityTheory_RgBcC_Cxb_toLin__smul_one_11ae18db0d98
-- name    : P2M_PositivityTheory_RgBcC_Cxb_toLin__smul_one_11ae18db0d98
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:15.884548+00:00
-- url     : https://prove2.me/theorems/3ae19137-9160-5b07-b9f8-a64c4928a3f5
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb to Lin  smul one 11ae18db0d98: P2 M Positivity Theory Rg Bc C Cxb to Lin  smul one 11ae18db0d98
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb to Lin  smul one 11ae18db0d98 construction uses the P2 M Positivity Theory Rg Bc C Cxb to Lin  smul one 11ae18db0d98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L18-L19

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

theorem P2M_PositivityTheory_RgBcC_Cxb_toLin__smul_one_11ae18db0d98 (s : ℂ) : Matrix.toLin' (s • (1 : Matrix (Md n) (Md n) ℂ)) = s • LinearMap.id := by sorry

alias «PositivityTheory».«RgBcC».«Cxb».«toLin'_smul_one» := P2M_PositivityTheory_RgBcC_Cxb_toLin__smul_one_11ae18db0d98
