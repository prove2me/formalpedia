-- Prove2me | Theorems.hex_35.hex_e0.Thm_GlobalTheory_SepAverage_exists_proj
-- name    : GlobalTheory.SepAverage.exists_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:43.525439+00:00
-- url     : https://prove2.me/theorems/35e02f87-ba61-419a-98a1-191ab3e7850f
-- title:
--   Sep Average: exists proj
-- statement:
--   The Sep Average construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L8-L15

import Mathlib
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepAverage
variable {C : Type} [CommRing C] {H : Type*} [AddCommGroup H] [Module C H]

theorem GlobalTheory.SepAverage.exists_proj (E' M : Submodule C H) (h : IsCompl E' M) :
    ∃ σ : Module.End C H, (∀ e ∈ E', σ e = 0) ∧ ∀ u, u - σ u ∈ E' := by sorry
