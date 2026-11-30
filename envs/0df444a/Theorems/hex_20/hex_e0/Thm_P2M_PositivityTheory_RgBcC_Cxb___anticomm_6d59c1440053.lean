-- Prove2me | Theorems.hex_20.hex_e0.Thm_P2M_PositivityTheory_RgBcC_Cxb___anticomm_6d59c1440053
-- name    : P2M_PositivityTheory_RgBcC_Cxb___anticomm_6d59c1440053
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:32.774758+00:00
-- url     : https://prove2.me/theorems/20e051f5-05d2-5dca-85e7-18fb9747498a
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb   anticomm 6d59c1440053: P2 M Positivity Theory Rg Bc C Cxb   anticomm 6d59c1440053
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb   anticomm 6d59c1440053 construction uses the P2 M Positivity Theory Rg Bc C Cxb   anticomm 6d59c1440053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L39-L40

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

theorem P2M_PositivityTheory_RgBcC_Cxb___anticomm_6d59c1440053 (a b : Md n → ℂ) : ιE n a * ιE n b = -(ιE n b * ιE n a) := by sorry

alias «PositivityTheory».«RgBcC».«Cxb».«ι_anticomm» := P2M_PositivityTheory_RgBcC_Cxb___anticomm_6d59c1440053
