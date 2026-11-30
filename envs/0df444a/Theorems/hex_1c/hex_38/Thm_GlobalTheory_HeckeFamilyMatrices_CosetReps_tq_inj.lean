-- Prove2me | Theorems.hex_1c.hex_38.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tq_inj
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.tq_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:07.962142+00:00
-- url     : https://prove2.me/theorems/1c382e2e-1eba-5d1b-947c-fe39e21f724d
-- title:
--   Coset Reps: tq inj
-- statement:
--   The Coset Reps construction uses the tq inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L228-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L228-L242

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.tq_inj {q : ℕ} (hq : q.Prime) (σ g g' : SL(2, ℤ)) (i i' : Fin (q + 1))
    (h : mat g * tqFam q σ i = mat g' * tqFam q σ i') : i = i' := by sorry
