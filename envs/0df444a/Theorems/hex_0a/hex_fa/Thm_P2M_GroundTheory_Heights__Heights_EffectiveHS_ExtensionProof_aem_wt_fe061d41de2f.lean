-- Prove2me | Theorems.hex_0a.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:24.750775+00:00
-- url     : https://prove2.me/theorems/0afac959-5dc4-4a66-949c-69ef9325c098
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem wt fe061d41de2f: P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem wt fe061d41de2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem wt fe061d41de2f construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem wt fe061d41de2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L99-L103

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
variable {X : EmbDatum D}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f (X : EmbDatum D) (m : ℕ) (k : Fin X.A.n) :
    AEMeasurable (fun y => X.wt m k ((X.A.chart k).symm y)) (volume.restrict (piece X.A k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«aem_wt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f
