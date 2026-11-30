-- Prove2me | Theorems.hex_1f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:44.174972+00:00
-- url     : https://prove2.me/theorems/1fa8cf5f-5911-4780-9912-1b4d3d529288
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles abs zonal Kernel le 446df3212d82: P2 M Ground Theory Heights  Heights Flag Bundles abs zonal Kernel le 446df3212d82
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles abs zonal Kernel le 446df3212d82 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles abs zonal Kernel le 446df3212d82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L110-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L110-L128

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82 {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Ioo (-1 : ℝ) 1) (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) :
    |zonalKernel c₁ c₂| ≤ -(1 / 2) * Real.log ((1 - c₁ ^ 2) / 4) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«abs_zonalKernel_le» := P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
