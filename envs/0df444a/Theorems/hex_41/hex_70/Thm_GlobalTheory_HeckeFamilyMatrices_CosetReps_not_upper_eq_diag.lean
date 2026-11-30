-- Prove2me | Theorems.hex_41.hex_70.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_not_upper_eq_diag
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.not_upper_eq_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:05.537384+00:00
-- url     : https://prove2.me/theorems/417067a3-852f-52c1-a472-801ad3f4a20f
-- title:
--   Coset Reps: not upper eq diag
-- statement:
--   The Coset Reps construction uses the not upper eq diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L139-L144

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.not_upper_eq_diag {p i : ℕ} (hp : p.Prime) (k s : Matrix (Fin 2) (Fin 2) ℤ)
    (h : !![1, (i : ℤ); 0, (p : ℤ)] = k * (s * dg p 1)) : False := by sorry
