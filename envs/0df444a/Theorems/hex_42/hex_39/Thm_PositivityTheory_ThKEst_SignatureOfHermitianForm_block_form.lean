-- Prove2me | Theorems.hex_42.hex_39.Thm_PositivityTheory_ThKEst_SignatureOfHermitianForm_block_form
-- name    : PositivityTheory.ThKEst.SignatureOfHermitianForm.block_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:12:32.227475+00:00
-- url     : https://prove2.me/theorems/42396903-dd8b-5654-ba34-d5ac4d409f28
-- title:
--   Signature Of Hermitian Form: block form
-- statement:
--   The Signature Of Hermitian Form construction uses the block form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L38-L42

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.SignatureOfHermitianForm

theorem PositivityTheory.ThKEst.SignatureOfHermitianForm.block_form {r s : ℕ} (w : Fin r ⊕ Fin s → ℂ) :
    w ⬝ᵥ (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 (-1 : Matrix (Fin s) (Fin s) ℂ)) *ᵥ star w
      = ((∑ i, Complex.normSq (w (Sum.inl i)) - ∑ j, Complex.normSq (w (Sum.inr j)) : ℝ) : ℂ) := by sorry
