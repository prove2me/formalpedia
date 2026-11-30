-- Prove2me | Theorems.hex_26.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:02.677937+00:00
-- url     : https://prove2.me/theorems/26e52a37-4567-5651-ad0e-cfb98c6b0e63
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral le of liminf 62f57cd8ba49: P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral le of liminf
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral le of liminf 62f57cd8ba49 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral le of liminf 62f57cd8ba49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L62-L76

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49 (A : FinHolAtlas D U) (f : ℕ → Fin A.n → U → ℝ≥0∞)
    (g : Fin A.n → U → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ m k, AEMeasurable (fun y => f m k ((A.chart k).symm y)) (volume.restrict (piece A k)))
    (hB : ∀ m, chartIntegral A (f m) ≤ B) (hg : ∀ k x, g k x ≤ liminf (fun m => f m k x) atTop) :
    chartIntegral A g ≤ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«chartIntegral_le_of_liminf» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
