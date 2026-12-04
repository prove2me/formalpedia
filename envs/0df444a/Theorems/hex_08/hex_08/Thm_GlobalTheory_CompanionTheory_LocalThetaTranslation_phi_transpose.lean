-- Prove2me | Theorems.hex_08.hex_08.Thm_GlobalTheory_CompanionTheory_LocalThetaTranslation_phi_transpose
-- name    : GlobalTheory.CompanionTheory.LocalThetaTranslation.phi_transpose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:38:02.394554+00:00
-- url     : https://prove2.me/theorems/0808d49d-75cc-511b-ba57-fa7abcfbf293
-- title:
--   Local Theta Translation: phi transpose
-- statement:
--   The Local Theta Translation construction uses the phi transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L12-L24

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_20.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjEqSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalThetaTranslation

theorem GlobalTheory.CompanionTheory.LocalThetaTranslation.phi_transpose (n : ℕ) (R : Type) [CommRing R] :
    (GlobalTheory.Tw.Phi n R)ᵀ = ((-1 : R) ^ (n + 1)) • GlobalTheory.Tw.Phi n R := by sorry
