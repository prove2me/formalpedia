-- Prove2me | Theorems.hex_26.hex_93.Thm_GlobalTheory_T_azumaya_free_rank_sq_equiv_matrix_over_local
-- name    : GlobalTheory.T.azumaya_free_rank_sq_equiv_matrix_over_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:53:13.520887+00:00
-- url     : https://prove2.me/theorems/2693238d-d9c7-4d3b-8f37-cb53697b74c4
-- title:
--   T: azumaya free rank sq equiv matrix over local
-- statement:
--   The T construction uses the azumaya free rank sq equiv matrix over local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocalStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocalStatement.lean#L5-L8

import Mathlib
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocal
import Mathlib
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.azumaya_free_rank_sq_equiv_matrix_over_local : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
