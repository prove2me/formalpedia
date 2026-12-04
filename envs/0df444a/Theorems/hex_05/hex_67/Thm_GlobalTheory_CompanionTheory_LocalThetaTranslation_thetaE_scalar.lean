-- Prove2me | Theorems.hex_05.hex_67.Thm_GlobalTheory_CompanionTheory_LocalThetaTranslation_thetaE_scalar
-- name    : GlobalTheory.CompanionTheory.LocalThetaTranslation.thetaE_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:36:59.578156+00:00
-- url     : https://prove2.me/theorems/0567ad2d-b00a-5a06-8477-104441e9e977
-- title:
--   Local Theta Translation: theta E scalar
-- statement:
--   The Local Theta Translation construction uses the theta E scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L76-L86

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_20.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjEqSign
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.LocalThetaTranslation.thetaE_scalar {n : ℕ} (t : Eˣ) :
    (thetaE E n (GeneralLinearGroup.scalar (Fin n) t)).val =
      (conjE E (t : E))⁻¹ • (1 : Matrix (Fin n) (Fin n) E) := by sorry
