-- Prove2me | Theorems.hex_35.hex_5a.Thm_P2M_PositivityTheory_RgBcC_frCont__66d37cb0f934
-- name    : P2M_PositivityTheory_RgBcC_frCont__66d37cb0f934
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:46:32.958407+00:00
-- url     : https://prove2.me/theorems/355a096f-a3e9-543b-9ea0-d1b7684635c0
-- title:
--   P2 M Positivity Theory Rg Bc C fr Cont  66d37cb0f934: P2 M Positivity Theory Rg Bc C fr Cont  66d37cb0f934
-- statement:
--   The P2 M Positivity Theory Rg Bc C fr Cont  66d37cb0f934 construction uses the P2 M Positivity Theory Rg Bc C fr Cont  66d37cb0f934 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L91-L96

import Definitions.hex_b9.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrMulK
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
import Definitions.hex_30.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_AdjointInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.CxeAvg
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_RgBcC_frCont__66d37cb0f934 (hF : MatrixFrechetDerivativeAtZeroLaws) (hA : Avg) : FrCont := by sorry

alias «PositivityTheory».«RgBcC».«frCont'» := P2M_PositivityTheory_RgBcC_frCont__66d37cb0f934
