-- Prove2me | Theorems.hex_44.hex_8b.Thm_GlobalTheory_T_positive_quadratic_lower_bound
-- name    : GlobalTheory.T.positive_quadratic_lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:38.566261+00:00
-- url     : https://prove2.me/theorems/448ba395-b4c9-4387-9ea6-c87a93d5c361
-- title:
--   T: positive quadratic lower bound
-- statement:
--   The T construction uses the positive quadratic lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveQuadraticLowerBoundStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveQuadraticLowerBoundStatement.lean#L6-L9

import Mathlib
import Definitions.hex_1d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBound
import Mathlib
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.positive_quadratic_lower_bound : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re := by sorry
