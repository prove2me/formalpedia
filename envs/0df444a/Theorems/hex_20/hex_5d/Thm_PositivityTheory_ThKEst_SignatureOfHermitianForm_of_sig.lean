-- Prove2me | Theorems.hex_20.hex_5d.Thm_PositivityTheory_ThKEst_SignatureOfHermitianForm_of_sig
-- name    : PositivityTheory.ThKEst.SignatureOfHermitianForm.of_sig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:42:11.490015+00:00
-- url     : https://prove2.me/theorems/205dd1a1-0886-5a05-baff-7a45d021d473
-- title:
--   Signature Of Hermitian Form: of sig
-- statement:
--   The Signature Of Hermitian Form construction uses the of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L107-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L107-L124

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

theorem PositivityTheory.ThKEst.SignatureOfHermitianForm.of_sig {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (τ : E →+* ℂ) (hτ : ∀ x, τ (σ x) = star (τ x)) {n r s : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : ℂ) (hc : c ≠ 0)
    (h : HasSig (c • J.map τ) r s) :
    J.det ≠ 0 ∧ r + s = n ∧ ∀ fr : Frame σ J, fr.IsGood → fr.r ≤ min r s := by sorry
