-- Prove2me | Theorems.hex_0c.hex_9b.Thm_PositivityTheory_ThKEst_SignatureOfHermitianForm_sig_sq
-- name    : PositivityTheory.ThKEst.SignatureOfHermitianForm.sig_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:29.202299+00:00
-- url     : https://prove2.me/theorems/0c9bb35f-2d48-5343-b51d-4671807f0546
-- title:
--   Signature Of Hermitian Form: sig sq
-- statement:
--   The Signature Of Hermitian Form construction uses the sig sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L13-L36

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem PositivityTheory.ThKEst.SignatureOfHermitianForm.sig_sq {n r s : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : r + s = n) (A : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ)
    (hA : Aᵀ * M * A.map star = Matrix.fromBlocks 1 0 0 (-1)) :
    M.det ≠ 0 ∧ Function.Surjective A.mulVec := by sorry
