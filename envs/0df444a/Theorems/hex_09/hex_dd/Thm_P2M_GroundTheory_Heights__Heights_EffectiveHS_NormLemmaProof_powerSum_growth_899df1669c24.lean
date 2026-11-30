-- Prove2me | Theorems.hex_09.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:26.513902+00:00
-- url     : https://prove2.me/theorems/09ddf273-c4f3-566a-85a8-6e4d8aefbc14
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum growth 899df1669c24: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum growth 899df1669c24
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum growth 899df1669c24 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum growth 899df1669c24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L348-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L348-L385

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24 {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ} {u : MS → ℂ}
    {C : ℝ} {m : ℕ} (hcov : IsCoveringOfDegree z B δ)
    (hgrowth : ∀ p, ‖u p‖ ≤ C * (1 + normSq (z p)) ^ ((m : ℝ) / 2)) (v : Fin n → ℂ) (j : ℕ)
    (t : ℂ) (ht : t • v ∈ B) :
    ‖∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j‖ ≤
      (δ * max C 0 ^ j * (1 + Real.sqrt (normSq v)) ^ (m * j)) * (1 + ‖t‖) ^ (m * j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«powerSum_growth» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24
