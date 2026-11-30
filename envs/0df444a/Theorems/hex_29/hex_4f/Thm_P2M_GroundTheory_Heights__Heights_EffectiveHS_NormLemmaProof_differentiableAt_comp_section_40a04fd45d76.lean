-- Prove2me | Theorems.hex_29.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:33.540794+00:00
-- url     : https://prove2.me/theorems/294faf9f-ea61-5def-87b6-9431e726977f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof differentiable At comp section 40a04fd45d76: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof differentiable At comp
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof differentiable At comp section 40a04fd45d76 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof differentiable At comp section 40a04fd45d76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L307-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L307-L323

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76 {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) {σ : (Fin n → ℂ) → MS} {x₀ : Fin n → ℂ}
    (hc : ContinuousAt σ x₀) (hz : ∀ᶠ y in 𝓝 x₀, z (σ y) = y) :
    DifferentiableAt ℂ (u ∘ σ) x₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«differentiableAt_comp_section» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76
