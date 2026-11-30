-- Prove2me | Theorems.hex_2f.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:55:37.50237+00:00
-- url     : https://prove2.me/theorems/2f7afdec-da8e-5cd4-8cb1-b1919698926b
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum transform ea7455d67ccd: P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum transform ea7455d67ccd
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum transform ea7455d67ccd construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S ssum transform ea7455d67ccd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L104-L109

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
variable (X : EmbDatum D)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd (Z : ZeroDatum X) (j c : Fin X.A.n) (x : X.U)
    (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    ∑ i, ‖Z.s i j x‖ ^ 2 = ‖X.L.g j c x‖ ^ 2 * ∑ i, ‖Z.s i c x‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«ssum_transform» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd
