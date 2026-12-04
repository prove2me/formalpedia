-- Prove2me | Theorems.hex_07.hex_75.Thm_GlobalTheory_CompanionTheory_DegRightProof_frame_right
-- name    : GlobalTheory.CompanionTheory.DegRightProof.frame_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:57:58.961394+00:00
-- url     : https://prove2.me/theorems/07753104-c186-5afc-94e5-3e73e96fd1c2
-- title:
--   Deg Right Proof: frame right
-- statement:
--   The Deg Right Proof construction uses the frame right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameRight.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameRight.lean#L13-L16

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
import Definitions.hex_ff.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GlobalTheory.CompanionTheory.DegMoveProof
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegRightProof

theorem GlobalTheory.CompanionTheory.DegRightProof.frame_right {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ} (x h : GA E n)
    (M : Matrix (Fin n) (Fin k) (Ad E)) :
    h.val * (((x * h)⁻¹ : GA E n).val * M) = (x⁻¹ : GA E n).val * M := by sorry
