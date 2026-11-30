-- Prove2me | Theorems.hex_03.hex_97.Thm_GlobalTheory_adjoint_injective_surjective_and_positive_scalar
-- name    : GlobalTheory.adjoint_injective_surjective_and_positive_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:22:06.918342+00:00
-- url     : https://prove2.me/theorems/0397237f-d989-4fe7-be92-8416073401f7
-- title:
--   Global Theory: adjoint injective surjective and positive scalar
-- statement:
--   The Global Theory construction uses the adjoint injective surjective and positive scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdjointInjectiveSurjectiveAndPositiveScalar.lean#L7-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdjointInjectiveSurjectiveAndPositiveScalar.lean#L7-L66

import Mathlib
import Definitions.hex_a0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointInjectiveSurjectiveAndPositiveScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.adjoint_injective_surjective_and_positive_scalar :
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] F),
      (Function.Injective (LinearMap.adjoint A) → Function.Surjective A) ∧
      (∀ (U : Submodule ℂ F) (l : ℂ), l ≠ 0 →
        (∀ x ∈ U, ∀ y, ⟪LinearMap.adjoint A x, LinearMap.adjoint A y⟫_ℂ = l * ⟪x, y⟫_ℂ) →
        ∃ l' : ℝ, 0 < l' ∧
          (∀ x ∈ U, ∀ y, ⟪LinearMap.adjoint A x, LinearMap.adjoint A y⟫_ℂ = (l' : ℂ) * ⟪x, y⟫_ℂ) ∧
          ∀ x ∈ U, A (LinearMap.adjoint A x) = (l' : ℂ) • x) := by sorry
