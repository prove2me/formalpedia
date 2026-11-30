-- Prove2me | Theorems.hex_1f.hex_0b.Thm_GlobalTheory_T_singular_values_submatrix
-- name    : GlobalTheory.T.singular_values_submatrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:35:19.800543+00:00
-- url     : https://prove2.me/theorems/1f0b6763-fc0e-43e8-9647-cbe44432e80a
-- title:
--   T: singular values submatrix
-- statement:
--   The T construction uses the singular values submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrixStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrixStatement.lean#L5-L6

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix
import Mathlib
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.singular_values_submatrix : ∀ (p q : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ι ≃ Fin p) (β : κ ≃ Fin q) (B : Matrix (Fin p) (Fin q) ℂ), (Matrix.toEuclideanLin (B.submatrix α β) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι).singularValues = (Matrix.toEuclideanLin B : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)).singularValues := by sorry
