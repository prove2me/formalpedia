-- Prove2me | Theorems.hex_31.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_volume_3f2e1e19fb18
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_volume_3f2e1e19fb18
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:38.172854+00:00
-- url     : https://prove2.me/theorems/31a1a453-e296-509b-8d19-fdace55bddb9
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone volume 3f2e1e19fb18: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone volume 3f2e1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone volume 3f2e1e19fb18 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone volume 3f2e1e19fb18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L179-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L179-L248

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_volume_3f2e1e19fb18 {s : Set E3} (hs : MeasurableSet s) :
    3 * volume {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s} =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ c in Ioo (-1 : ℝ) 1,
        s.indicator 1 (spherePoint c φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«cone_volume» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_volume_3f2e1e19fb18
