-- Prove2me | Theorems.hex_2a.hex_c1.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archBump
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_archBump
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:19.118294+00:00
-- url     : https://prove2.me/theorems/2ac1b684-4590-533b-bf38-49085daeef52
-- title:
--   Automorphic Form: exists arch Bump
-- statement:
--   The Automorphic Form construction uses the exists arch Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L396-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L396-L511

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.exists_archBump (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] {N : Set (archGroup K n)}
    (hN : N ∈ 𝓝 (1 : archGroup K n)) :
    ∃ ρ : archGroup K n → ℝ, (∀ a, 0 ≤ ρ a) ∧
      (isExpLieAlgebra K n).IsTestFunction (fun a => (ρ a : ℂ)) ∧ ∫ a, ρ a ∂ν = 1 ∧
      (∀ a, ρ a⁻¹ = ρ a) ∧ (∀ k ∈ archCompact K n, ∀ a, ρ (k * a * k⁻¹) = ρ a) ∧
      (∀ a, ρ a ≠ 0 → a ∈ N) ∧ (∀ a, ρ a ≠ 0 → ∃ X : archLie K n, a = (isExpLieAlgebra K n).expG X) := by sorry
