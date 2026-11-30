-- Prove2me | Theorems.hex_1f.hex_d1.Thm_P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_mixed__845074af72a1
-- name    : P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_mixed__845074af72a1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:15.161427+00:00
-- url     : https://prove2.me/theorems/1fd179b4-9d5b-5c29-a0b7-2e113e934fa8
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Chain Of2 mixed  845074af72a1: P2 M Positivity Theory Rg Bc C Lf St Chain Of2 mixed  845074af72a1
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Chain Of2 mixed  845074af72a1 construction uses the P2 M Positivity Theory Rg Bc C Lf St Chain Of2 mixed  845074af72a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L40-L48

import Definitions.hex_63.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_EpowCongr
import Definitions.hex_99.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FderivApplyConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Set Filter
open scoped ContDiff Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainOf2
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt.ChainPf
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_mixed__845074af72a1 {U : ℝ × Mat n → W} {O : Set (ℝ × Mat n)} (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) {q : ℝ × Mat n}
    (hq : q ∈ O) (a b : ℝ × Mat n) :
    fderiv ℝ (fun q' => fderiv ℝ U q' a) q b = fderiv ℝ (fun q' => fderiv ℝ U q' b) q a := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«ChainOf2».«mixed'» := P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_mixed__845074af72a1
