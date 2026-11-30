-- Prove2me | Theorems.hex_21.hex_30.Thm_GlobalTheory_CompanionTheory_ContAutForm_continuous_of_isAutForm_totallyComplex
-- name    : GlobalTheory.CompanionTheory.ContAutForm.continuous_of_isAutForm_totallyComplex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:37.268467+00:00
-- url     : https://prove2.me/theorems/2130beff-ff51-5207-938f-db30aad83290
-- title:
--   Cont Aut Form: continuous of is Aut Form totally Complex
-- statement:
--   The Cont Aut Form construction uses the continuous of is Aut Form totally Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOfIsAutFormTotallyComplex.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOfIsAutFormTotallyComplex.lean#L10-L12

import Mathlib
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_6d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfIsAutFormTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAutForm
open GlobalTheory.CuspRep

theorem GlobalTheory.CompanionTheory.ContAutForm.continuous_of_isAutForm_totallyComplex (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ)
    (φ : Sm E N) (h : IsAutForm φ) : Continuous φ.1 := by sorry
