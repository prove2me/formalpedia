-- Prove2me | Theorems.hex_2a.hex_bc.Thm_GroundTheory_Automorphic_PseudoEisenstein_differentiableOn_integral_of_bound
-- name    : GroundTheory.Automorphic.PseudoEisenstein.differentiableOn_integral_of_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:59.92999+00:00
-- url     : https://prove2.me/theorems/2abcc5c9-b161-48e9-b30c-1eb5a1a120d4
-- title:
--   Pseudo Eisenstein: differentiable On integral of bound
-- statement:
--   The Pseudo Eisenstein construction uses the differentiable On integral of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/InnerProductParamHolo.lean#L12-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/InnerProductParamHolo.lean#L12-L71

import Mathlib
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.PseudoEisenstein

theorem GroundTheory.Automorphic.PseudoEisenstein.differentiableOn_integral_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : ∀ x, DifferentiableOn ℂ (fun s => F s x) U)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (F s) μ)
    (hbound : ∀ s₀ ∈ U, ∃ ε > 0, closedBall s₀ ε ⊆ U ∧ ∃ B : α → ℝ, Integrable B μ ∧
      ∀ s ∈ closedBall s₀ ε, ∀ x, ‖F s x‖ ≤ B x) :
    DifferentiableOn ℂ (fun s => ∫ x, F s x ∂μ) U := by sorry
