-- Prove2me | Theorems.hex_07.hex_5c.Thm_GlobalTheory_T_div_mem_subalgebra_of_valuation_le_one_of_uniformizer
-- name    : GlobalTheory.T.div_mem_subalgebra_of_valuation_le_one_of_uniformizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:23.838328+00:00
-- url     : https://prove2.me/theorems/075c9121-28d1-478a-87a2-3f26862f93c5
-- title:
--   T: div mem subalgebra of valuation le one of uniformizer
-- statement:
--   The T construction uses the div mem subalgebra of valuation le one of uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizerStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizerStatement.lean#L5-L8

import Mathlib
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizer
import Mathlib
import Definitions.hex_47.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.div_mem_subalgebra_of_valuation_le_one_of_uniformizer : ∀ (O Ω : Type) [CommRing O] [Field Ω] [Algebra O Ω] (v : Valuation Ω NNReal), (∀ x : Ω, v x ≤ 1 ↔ IsIntegral O x) →
  ∀ (B : Subalgebra O Ω), (∀ x ∈ B, v x ≤ 1) → ∀ π ∈ B, π ≠ 0 → v π < 1 → (∀ x ∈ B, v x < 1 → x / π ∈ B) →
  ∀ a ∈ B, ∀ b ∈ B, v (a / b) ≤ 1 → a / b ∈ B := by sorry
