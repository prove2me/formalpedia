-- Prove2me | Theorems.hex_3e.hex_09.Thm_GlobalTheory_exists_isCompl_isFullyInvariant_sum_images
-- name    : GlobalTheory.exists_isCompl_isFullyInvariant_sum_images
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:15.913539+00:00
-- url     : https://prove2.me/theorems/3e0965c3-a20f-4cbe-b240-aad2f77ca2a0
-- title:
--   Global Theory: exists is Compl is Fully Invariant sum images
-- statement:
--   The Global Theory construction uses the exists is Compl is Fully Invariant sum images property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjection.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjection.lean#L7-L27

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule

theorem GlobalTheory.exists_isCompl_isFullyInvariant_sum_images (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module R M] [IsSemisimpleModule R M] (x₀ : M) :
    ∃ C : Submodule R M, IsCompl (⨆ f : (R ∙ x₀) →ₗ[R] M, LinearMap.range f) C ∧
      C.IsFullyInvariant := by sorry
