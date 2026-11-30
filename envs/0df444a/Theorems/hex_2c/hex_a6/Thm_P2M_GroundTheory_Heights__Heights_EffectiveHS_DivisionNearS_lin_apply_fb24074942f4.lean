-- Prove2me | Theorems.hex_2c.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lin_apply_fb24074942f4
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lin_apply_fb24074942f4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:55:58.745489+00:00
-- url     : https://prove2.me/theorems/2ca69ec7-fff5-5931-a592-b09222181461
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S lin apply fb24074942f4: P2 M Ground Theory Heights  Heights Effective HS Division Near S lin apply fb24074942f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S lin apply fb24074942f4 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S lin apply fb24074942f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L72-L74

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lin_apply_fb24074942f4 (a : Fin X.N → ℂ) (j : Fin X.A.n) (x : X.U) :
    lin X.e a j x = ∑ k, a k * X.e k j x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«lin_apply» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lin_apply_fb24074942f4
