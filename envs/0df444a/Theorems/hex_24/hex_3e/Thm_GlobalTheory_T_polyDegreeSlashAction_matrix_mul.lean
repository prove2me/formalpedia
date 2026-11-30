-- Prove2me | Theorems.hex_24.hex_3e.Thm_GlobalTheory_T_polyDegreeSlashAction_matrix_mul
-- name    : GlobalTheory.T.polyDegreeSlashAction_matrix_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:14.879501+00:00
-- url     : https://prove2.me/theorems/243edc61-71c9-57a5-b515-f7ea40f3724d
-- title:
--   T: poly Degree Slash Action matrix mul
-- statement:
--   The T construction uses the poly Degree Slash Action matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionMatrixMulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionMatrixMulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMul
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMulStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polyDegreeSlashAction_matrix_mul : ∀ (w : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]), p ∈ degreeLT ℂ (w + 1) → slP w (A * B) p = slP w B (slP w A p) := by sorry
