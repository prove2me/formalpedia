-- Prove2me | Theorems.hex_44.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_setLIntegral_piece_le_chart_b207e3e08782
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_setLIntegral_piece_le_chart_b207e3e08782
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:55:48.117294+00:00
-- url     : https://prove2.me/theorems/446b8bf6-c36c-5639-8de1-38adccb1c81f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S set LIntegral piece le chart b207e3e08782: P2 M Ground Theory Heights  Heights Effective HS Division Near S set LIntegral piece le char
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S set LIntegral piece le chart b207e3e08782 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S set LIntegral piece le chart b207e3e08782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L24-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L24-L62

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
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
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_setLIntegral_piece_le_chart_b207e3e08782 {U : Type} [TopologicalSpace U] (A : FinHolAtlas D U)
    (f : Fin A.n → U → ℝ≥0∞) (c : Fin A.n) (W : Set U) (hW : IsOpen W)
    (hWc : W ⊆ (A.chart c).source)
    (hf : ∀ j, ∀ p ∈ (A.chart j).source ∩ W,
      f j p = ENNReal.ofReal (‖jac A j c p‖ ^ 2) * f c p) (j : Fin A.n) :
    ∫⁻ y in piece A j ∩ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' W), f j ((A.chart j).symm y) ≤
      ∫⁻ z in A.chart c '' W, f c ((A.chart c).symm z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«setLIntegral_piece_le_chart» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_setLIntegral_piece_le_chart_b207e3e08782
