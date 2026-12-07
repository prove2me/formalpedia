-- Prove2me | Theorems.hex_02.hex_1e.Thm_GlobalTheory_CompanionTheory_FmPowP_actS_sum
-- name    : GlobalTheory.CompanionTheory.FmPowP.actS_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:23.878487+00:00
-- url     : https://prove2.me/theorems/021e61fd-4c33-51df-9728-b588df488c33
-- title:
--   Fm Pow P: act S sum
-- statement:
--   The Fm Pow P construction uses the act S sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L361-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L361-L383

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.FmPowP.actS_sum (hAct : ActAlg) {S : Set (Pl E)} (hS : IsSection S) {φ₁ φ₂ : ∀ w : Pl E, LF a b w}
    (hφ₁ : IsTestP φ₁) (hφ₂ : IsTestP φ₂) (i : Slot S) {ι : Type} (s : Finset ι) {G : ι → H E a b → ℂ}
    (hG : ∀ j ∈ s, HasLev (G j)) : actS φ₁ φ₂ i (∑ j ∈ s, G j) = ∑ j ∈ s, actS φ₁ φ₂ i (G j) := by sorry
