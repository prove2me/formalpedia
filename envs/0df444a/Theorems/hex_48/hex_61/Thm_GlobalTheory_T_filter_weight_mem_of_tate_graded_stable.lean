-- Prove2me | Theorems.hex_48.hex_61.Thm_GlobalTheory_T_filter_weight_mem_of_tate_graded_stable
-- name    : GlobalTheory.T.filter_weight_mem_of_tate_graded_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:00.275975+00:00
-- url     : https://prove2.me/theorems/48611f35-9fdc-5fa7-8cc9-b32650bbf360
-- title:
--   T: filter weight mem of tate graded stable
-- statement:
--   The T construction uses the filter weight mem of tate graded stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateWeightGradedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateWeightGradedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGraded
import Mathlib
import Definitions.hex_4d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGradedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.filter_weight_mem_of_tate_graded_stable : ∀ {C σ Γ : Type} [Field C] [Group Γ] [MulSemiringAction Γ C] (χ : Γ →* Cˣ), (∀ m : ℤ, m ≠ 0 → ∀ a : C, (∀ g : Γ, g • a = ((χ g ^ m : Cˣ) : C) * a) → a = 0) → ∀ (w : σ → ℤ) (J : Submodule C (σ →₀ C)), (∀ g : Γ, ∀ φ ∈ J, ∃ ψ ∈ J, ∀ m, ψ m = ((χ g ^ w m : Cˣ) : C) * (g • φ m)) → ∀ φ ∈ J, ∀ d : ℤ, φ.filter (fun m => w m = d) ∈ J := by sorry
