-- Prove2me | Theorems.hex_09.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_minorRatio_lift_2afd50cee630
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_minorRatio_lift_2afd50cee630
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:42:20.676354+00:00
-- url     : https://prove2.me/theorems/094f83b3-8336-4b5a-af3b-acd4c2189754
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous minor Ratio lift 2afd50cee630: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous minor Rat
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous minor Ratio lift 2afd50cee630 construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds continuous minor Ratio lift 2afd50cee630 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ContinuousMinorRatioLift.lean#L98-L108

import Mathlib
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_ef.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ContinuousMinorRatioLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_minorRatio_lift_2afd50cee630 [DecidableEq K'] (b : ((k : K') → ι' k) → ℂ) :
    Continuous (fun x' : R.X => minorRatio b (segre (R.lift x' x'))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«continuous_minorRatio_lift» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_minorRatio_lift_2afd50cee630
