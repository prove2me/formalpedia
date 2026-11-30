-- Prove2me | Theorems.hex_01.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:04.121014+00:00
-- url     : https://prove2.me/theorems/011dd30c-9f9d-55fa-9075-f2f6e220af35
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof norm Sq smul e76505b6bdae: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof norm Sq smul e76505b6bdae
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof norm Sq smul e76505b6bdae construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof norm Sq smul e76505b6bdae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L188-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L188-L189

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae {n : ℕ} (t : ℂ) (v : Fin n → ℂ) : normSq (t • v) = ‖t‖ ^ 2 * normSq v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«normSq_smul» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae
