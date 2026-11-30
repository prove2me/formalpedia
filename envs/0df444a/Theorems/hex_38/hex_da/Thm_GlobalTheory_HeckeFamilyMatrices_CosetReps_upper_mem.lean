-- Prove2me | Theorems.hex_38.hex_da.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:40.027014+00:00
-- url     : https://prove2.me/theorems/38da068c-f29b-5e07-baf3-dd105f4424d2
-- title:
--   Coset Reps: upper mem
-- statement:
--   The Coset Reps construction uses the upper mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L109-L116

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.upper_mem (N l p j : ℕ) :
    ∃ γ₁ γ₂ : Lev N l, !![1, (j : ℤ); 0, (p : ℤ)] = mat γ₁ * dg 1 p * mat γ₂ := by sorry
