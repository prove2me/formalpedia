-- Prove2me | Theorems.hex_1c.hex_b7.Thm_GlobalTheory_NormBoundOfSpan_norm_le_of_mem_span
-- name    : GlobalTheory.NormBoundOfSpan.norm_le_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:40.675987+00:00
-- url     : https://prove2.me/theorems/1cb782dc-12b5-5ea3-a851-aabc197af6e8
-- title:
--   Norm Bound Of Span: norm le of mem span
-- statement:
--   The Norm Bound Of Span construction uses the norm le of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOfMemSpan.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOfMemSpan.lean#L5-L25

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormBoundOfSpan

theorem GlobalTheory.NormBoundOfSpan.norm_le_of_mem_span {K E ι : Type} [NormedField K] [AddCommGroup E] [Module K E]
    (φ : ι → E →ₗ[K] K) :
    ∀ f ∈ Submodule.span K (Set.range φ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ (p : E) (r : ℝ),
      (0 : ℝ) ≤ r → (∀ (j : ι), ‖(φ j : E → K) p‖ ≤ r) → ‖(f : E → K) p‖ ≤ C * r := by sorry
