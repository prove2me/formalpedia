-- Prove2me | Theorems.hex_3b.hex_a5.Thm_GlobalTheory_quadForm_unif_target
-- name    : GlobalTheory.quadForm_unif_target
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:03.869231+00:00
-- url     : https://prove2.me/theorems/3ba57e79-d7cb-5a68-8415-dae5b24a2a13
-- title:
--   Global Theory: quad Form unif target
-- statement:
--   The Global Theory construction uses the quad Form unif target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UniformlyNegDefiniteNearOfContinuousQuadFormFami.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UniformlyNegDefiniteNearOfContinuousQuadFormFami.lean#L59-L62

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_06.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UniformlyNegDefiniteNearOfContinuousQuadFormFami
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.quadForm_unif_target : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ),
    Continuous (fun p : ℝ × V => M p.1 p.2 p.2) → (∀ t v, v ≠ 0 → (M t v v).re < 0) →
    ∀ t₀ : ℝ, ∃ ε > 0, ∀ᶠ t in nhds t₀, ∀ x, (M t x x).re ≤ -(ε * ‖x‖ ^ 2) := by sorry
