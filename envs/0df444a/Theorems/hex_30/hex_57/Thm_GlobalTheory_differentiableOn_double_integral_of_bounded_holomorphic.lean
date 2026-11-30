-- Prove2me | Theorems.hex_30.hex_57.Thm_GlobalTheory_differentiableOn_double_integral_of_bounded_holomorphic
-- name    : GlobalTheory.differentiableOn_double_integral_of_bounded_holomorphic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:11.472332+00:00
-- url     : https://prove2.me/theorems/30574fa2-4117-592f-8fcd-b7cb0a49dff8
-- title:
--   Global Theory: differentiable On double integral of bounded holomorphic
-- statement:
--   The Global Theory construction uses the differentiable On double integral of bounded holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegral.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegral.lean#L69-L82

import Mathlib
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.differentiableOn_double_integral_of_bounded_holomorphic :
    ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (θ : β → α → ℂ) (H : ℂ → α → ℂ) (s₀ : ℂ) (r M : ℝ),
    (∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (fun p : β × α => θ p.1 p.2 * H s p.2) (ν.prod μ)) →
    (∀ a, DifferentiableOn ℂ (fun s => H s a) (Metric.ball s₀ r)) →
    (∀ s ∈ Metric.ball s₀ r, ∀ b a, ‖θ b a * H s a‖ ≤ M) →
    DifferentiableOn ℂ (fun s => ∫ b, ∫ a, θ b a * H s a ∂μ ∂ν) (Metric.ball s₀ r) := by sorry
