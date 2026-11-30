-- Prove2me | Theorems.hex_37.hex_36.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_cast_zero_of_mul
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.cast_zero_of_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:04.218193+00:00
-- url     : https://prove2.me/theorems/37365bb1-4b17-5365-b148-d20401791b44
-- title:
--   Coset Reps: cast zero of mul
-- statement:
--   The Coset Reps construction uses the cast zero of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L146-L151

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.cast_zero_of_mul {N l : ℕ} {x : ℤ} (h : (x : ZMod (N * l)) = 0) :
    (x : ZMod N) = 0 ∧ (x : ZMod l) = 0 := by sorry
