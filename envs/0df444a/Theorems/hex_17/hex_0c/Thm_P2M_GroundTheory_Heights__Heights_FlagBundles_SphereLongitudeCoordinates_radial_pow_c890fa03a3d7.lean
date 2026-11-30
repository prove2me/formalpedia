-- Prove2me | Theorems.hex_17.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:50.875194+00:00
-- url     : https://prove2.me/theorems/170cafd8-29f9-5b6c-a115-c3c1973a7010
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial pow c890fa03a3d7: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial pow c890fa03
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial pow c890fa03a3d7 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates radial pow c890fa03a3d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L104-L114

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7 {w : ℝ} (hw : 0 < w) :
    ∫⁻ ρ in Ioo 0 w, ENNReal.ofReal (ρ ^ 2 / w ^ 3) = 3⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«radial_pow» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7
