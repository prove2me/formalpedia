-- Prove2me | Theorems.hex_1b.hex_b7.Thm_P2M_PositivityTheory_RgBcC_frIso__948755b63f9c
-- name    : P2M_PositivityTheory_RgBcC_frIso__948755b63f9c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:46:33.402175+00:00
-- url     : https://prove2.me/theorems/1bb7752d-0245-510c-8ee6-67f269c50356
-- title:
--   P2 M Positivity Theory Rg Bc C fr Iso  948755b63f9c: P2 M Positivity Theory Rg Bc C fr Iso  948755b63f9c
-- statement:
--   The P2 M Positivity Theory Rg Bc C fr Iso  948755b63f9c construction uses the P2 M Positivity Theory Rg Bc C fr Iso  948755b63f9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L65-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L65-L89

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

theorem P2M_PositivityTheory_RgBcC_frIso__948755b63f9c (_hF : MatrixFrechetDerivativeAtZeroLaws) (hA : Avg) : FrIso := by sorry

alias «PositivityTheory».«RgBcC».«frIso'» := P2M_PositivityTheory_RgBcC_frIso__948755b63f9c
