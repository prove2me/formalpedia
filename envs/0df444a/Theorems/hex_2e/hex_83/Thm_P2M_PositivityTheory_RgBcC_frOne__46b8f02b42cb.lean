-- Prove2me | Theorems.hex_2e.hex_83.Thm_P2M_PositivityTheory_RgBcC_frOne__46b8f02b42cb
-- name    : P2M_PositivityTheory_RgBcC_frOne__46b8f02b42cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:49:46.849408+00:00
-- url     : https://prove2.me/theorems/2e8329b4-430e-44e9-ac7d-f52b9ac70f45
-- title:
--   P2 M Positivity Theory Rg Bc C fr One  46b8f02b42cb: P2 M Positivity Theory Rg Bc C fr One  46b8f02b42cb
-- statement:
--   The P2 M Positivity Theory Rg Bc C fr One  46b8f02b42cb construction uses the P2 M Positivity Theory Rg Bc C fr One  46b8f02b42cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L50-L54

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

theorem P2M_PositivityTheory_RgBcC_frOne__46b8f02b42cb (hF : MatrixFrechetDerivativeAtZeroLaws) (hA : Avg) : FrOne := by sorry

alias «PositivityTheory».«RgBcC».«frOne'» := P2M_PositivityTheory_RgBcC_frOne__46b8f02b42cb
