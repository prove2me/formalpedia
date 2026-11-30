-- Prove2me | Theorems.hex_0f.hex_18.Thm_GlobalTheory_sum_mem_span_range_le_of_isSimpleModule
-- name    : GlobalTheory.sum_mem_span_range_le_of_isSimpleModule
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:45:57.450936+00:00
-- url     : https://prove2.me/theorems/0f1810d5-cf43-5a55-898f-7c4f68e331fd
-- title:
--   Global Theory: sum mem span range le of is Simple Module
-- statement:
--   The Global Theory construction uses the sum mem span range le of is Simple Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMemSpanRangeLeOfIsSimpleModule.lean#L5-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMemSpanRangeLeOfIsSimpleModule.lean#L5-L33

import Mathlib
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMemSpanRangeLeOfIsSimpleModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.sum_mem_span_range_le_of_isSimpleModule :
    ∀ (A P M : Type) [Ring A] [Algebra ℂ A] [AddCommGroup P] [Module A P] [Module ℂ P] [IsScalarTower ℂ A P]
    [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M], IsSimpleModule A P →
    ∀ (n : ℕ) (T : Fin n → P →ₗ[A] M) (ξ : Fin n → P) (N : Submodule A M), ∑ i, T i (ξ i) ∈ N →
      ∑ i, T i (ξ i) ∈ Submodule.span ℂ {x | ∃ (S : P →ₗ[A] M) (y : P), LinearMap.range S ≤ N ∧ x = S y} := by sorry
