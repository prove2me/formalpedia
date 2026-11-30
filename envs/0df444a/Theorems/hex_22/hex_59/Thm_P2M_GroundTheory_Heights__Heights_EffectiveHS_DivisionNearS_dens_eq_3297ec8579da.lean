-- Prove2me | Theorems.hex_22.hex_59.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_eq_3297ec8579da
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_eq_3297ec8579da
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:09.949839+00:00
-- url     : https://prove2.me/theorems/2259a702-48d0-5567-9f79-2479e325df2e
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S dens eq 3297ec8579da: P2 M Ground Theory Heights  Heights Effective HS Division Near S dens eq 3297ec8579da
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S dens eq 3297ec8579da construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S dens eq 3297ec8579da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L52-L64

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_eq_3297ec8579da (X : EmbDatum D) (φA : TwistWeight X.A X.L₂ X.L D) (T : ℕ) (t : ℝ)
    (j : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source) (a S : ℝ) :
    a * S ^ (-(t + 1)) * Real.exp (-(φA.φ j x + ((T : ℝ) - 1 - t) * fsWeight X.e j x)) =
      a * Real.exp (-(φA.φ j x + (T : ℝ) * fsWeight X.e j x)) *
        (S ^ (-(t + 1)) * (∑ k, ‖X.e k j x‖ ^ 2) ^ (t + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«dens_eq» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_dens_eq_3297ec8579da
