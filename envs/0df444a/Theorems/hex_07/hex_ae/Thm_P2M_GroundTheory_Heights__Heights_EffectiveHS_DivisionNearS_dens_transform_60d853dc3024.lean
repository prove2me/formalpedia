-- Prove2me | Theorems.hex_07.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_transform_60d853dc3024
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_transform_60d853dc3024
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:10.184129+00:00
-- url     : https://prove2.me/theorems/07ae51e6-be30-5b30-8b24-8d0eee580441
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S dens transform 60d853dc3024: P2 M Ground Theory Heights  Heights Effective HS Division Near S dens transform 60d853dc3024
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S dens transform 60d853dc3024 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S dens transform 60d853dc3024 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L30-L50

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_transform_60d853dc3024 (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D)
    (T : ℕ) (t : ℝ) (F : Fin X.A.n → X.U → ℂ) (hF : F ∈ topSections X.A X.L₂ X.L (D + T))
    (j c : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    2 ^ D * ‖F j x‖ ^ 2 * (∑ i, ‖Z.s i j x‖ ^ 2) ^ (-(t + 1)) *
        Real.exp (-(φA.φ j x + ((T : ℝ) - 1 - t) * fsWeight X.e j x)) =
      ‖jac X.A j c x‖ ^ 2 * (2 ^ D * ‖F c x‖ ^ 2 * (∑ i, ‖Z.s i c x‖ ^ 2) ^ (-(t + 1)) *
        Real.exp (-(φA.φ c x + ((T : ℝ) - 1 - t) * fsWeight X.e c x))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«dens_transform» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_transform_60d853dc3024
