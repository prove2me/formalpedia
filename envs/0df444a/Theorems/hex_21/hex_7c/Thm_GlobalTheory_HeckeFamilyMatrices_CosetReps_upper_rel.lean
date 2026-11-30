-- Prove2me | Theorems.hex_21.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_rel
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:40.861796+00:00
-- url     : https://prove2.me/theorems/217c942c-fef0-5e22-853a-e4ae3a2fdeff
-- title:
--   Coset Reps: upper rel
-- statement:
--   The Coset Reps construction uses the upper rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L118-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L118-L137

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_rel {p i j : ℕ} (hi : i < p) (hj : j < p) (k : Matrix (Fin 2) (Fin 2) ℤ)
    (h : !![1, (i : ℤ); 0, (p : ℤ)] = k * !![1, (j : ℤ); 0, (p : ℤ)]) : i = j := by sorry
