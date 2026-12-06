-- Prove2me | Theorems.hex_46.hex_c3.Thm_GlobalTheory_T_matrix_completion_first_column
-- name    : GlobalTheory.T.matrix_completion_first_column
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T17:49:58.999932+00:00
-- url     : https://prove2.me/theorems/46c38179-ae2c-5213-97e8-94064beba5c0
-- title:
--   T: matrix completion first column
-- statement:
--   The T construction uses the matrix completion first column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixCompletionFirstColumnStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixCompletionFirstColumnStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCompletionFirstColumn
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_31.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCompletionFirstColumnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_completion_first_column : ∀ (m : ℕ) (v φ : Fin (m + 1) → ℂ), φ ⬝ᵥ v = 1 → ∃ P P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, P * P' = 1 ∧ (∀ i, P i 0 = v i) ∧ ∀ j, P' 0 j = φ j := by sorry
