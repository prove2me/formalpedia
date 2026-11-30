-- Prove2me | Theorems.hex_45.hex_85.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sum_mul_card_fiber
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.sum_mul_card_fiber
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:38.631326+00:00
-- url     : https://prove2.me/theorems/4585e1f6-55db-4147-8551-0c3d6a1e5a38
-- title:
--   Unique: sum mul card fiber
-- statement:
--   The Unique construction uses the sum mul card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L10-L18

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefId.Unique.sum_mul_card_fiber (T : Finset (Fin n × Fin n)) (g : Fin n × Fin n → Fin n) (v : Fin n → ℤ) :
    ∑ a, v a * ((T.filter fun p => g p = a).card : ℤ) = ∑ p ∈ T, v (g p) := by sorry
