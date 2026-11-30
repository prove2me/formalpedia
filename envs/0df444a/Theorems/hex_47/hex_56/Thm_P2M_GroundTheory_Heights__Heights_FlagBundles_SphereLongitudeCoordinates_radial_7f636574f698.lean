-- Prove2me | Theorems.hex_47.hex_56.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:47.102393+00:00
-- url     : https://prove2.me/theorems/4756e809-65ec-5eab-a8b4-ddefec0fc374
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial 7f636574f698: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial 7f636574f698
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial 7f636574f698 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial 7f636574f698 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L116-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L116-L162

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698 (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ∫⁻ z, (if ρ ^ 2 + z ^ 2 < 1 then g (z / Real.sqrt (ρ ^ 2 + z ^ 2)) else 0) =
      3⁻¹ * ∫⁻ c in Ioo (-1 : ℝ) 1, g c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«radial» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698
