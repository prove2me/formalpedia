-- Prove2me | Theorems.hex_0e.hex_50.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_reps
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_reps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:04.76774+00:00
-- url     : https://prove2.me/theorems/0e50f6b5-3128-5c47-acac-8b60e20c9314
-- title:
--   Coset Reps: diam reps
-- statement:
--   The Coset Reps construction uses the diam reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L386-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L386-L393

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_reps {N l : ℕ} (d : ZMod N) (σ : SL(2, ℤ)) (hσ : IsDiam N l d σ) :
    IsDCReps (Lev N l) (mat σ) (fun _ : Unit => mat σ) := by sorry
