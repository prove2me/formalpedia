-- Prove2me | Theorems.hex_2e.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_orbit_subsingleton_9efc238797e0
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_orbit_subsingleton_9efc238797e0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:26:38.891455+00:00
-- url     : https://prove2.me/theorems/2ef36636-3716-4553-a586-a40e080e2ed9
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds orbit subsingleton 9efc238797e0: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds orbit subsingleton 9efc238797
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds orbit subsingleton 9efc238797e0 construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds orbit subsingleton 9efc238797e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ProjectionPullbackZeroSetNull.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ProjectionPullbackZeroSetNull.lean#L19-L22

import Mathlib
import Definitions.hex_94.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_HasStrictFDerivAtEquiv
import Definitions.hex_96.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockGenFinite
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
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
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_orbit_subsingleton_9efc238797e0 (t : (Σ k', ι' k') → ℂ) :
    {x : R.X | R.lift x x ∉ mcPts J' ∧ SameOrbit (R.lift x x) t}.Subsingleton := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«orbit_subsingleton» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_orbit_subsingleton_9efc238797e0
