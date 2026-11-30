-- Prove2me | Theorems.hex_1f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:22:15.757136+00:00
-- url     : https://prove2.me/theorems/1f62feba-7929-4c45-949a-06292671ccdf
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles inner sphere Point 19f99427a0bb: P2 M Ground Theory Heights  Heights Flag Bundles inner sphere Point 19f99427a0bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles inner sphere Point 19f99427a0bb construction uses the P2 M Ground Theory Heights  Heights Flag Bundles inner sphere Point 19f99427a0bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L14-L18

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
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
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb (c₁ φ₁ c₂ φ₂ : ℝ) :
    ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ =
      c₁ * c₂ + Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) * Real.cos (φ₂ - φ₁) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«inner_spherePoint» := P2M_GroundTheory_Heights__Heights_FlagBundles_inner_spherePoint_19f99427a0bb
