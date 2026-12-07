-- Prove2me | Theorems.hex_27.hex_d2.Thm_GlobalTheory_CompanionTheory_CutOff_tauM_isUnit
-- name    : GlobalTheory.CompanionTheory.CutOff.tauM_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:22:17.41988+00:00
-- url     : https://prove2.me/theorems/27d21b89-fbd2-5302-ab7d-4034a7b42e53
-- title:
--   Cut Off: tau M is Unit
-- statement:
--   The Cut Off construction uses the tau M is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothCutoffTranslateContDiff.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothCutoffTranslateContDiff.lean#L54-L59

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_11.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.CutOff.tauM_isUnit {x : Fin k → Cinf E} (h : IsUnit (lastEnt x)) :
    IsUnit (Matrix.of (tauM x)) := by sorry
