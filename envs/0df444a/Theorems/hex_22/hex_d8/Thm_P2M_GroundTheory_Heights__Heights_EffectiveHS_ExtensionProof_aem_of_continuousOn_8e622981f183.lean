-- Prove2me | Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:59.709842+00:00
-- url     : https://prove2.me/theorems/22d853a3-1901-5ebf-8cd0-82927cdc9939
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem of continuous On 8e622981f183: P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem of continuous On 8e622981f183
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem of continuous On 8e622981f183 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem of continuous On 8e622981f183 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L34-L37

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183 {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] (A : FinHolAtlas D U) (k : Fin A.n) {f : (Fin D → ℂ) → β}
    (hf : ContinuousOn f (A.chart k).target) : AEMeasurable f (volume.restrict (piece A k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«aem_of_continuousOn» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
