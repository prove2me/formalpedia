-- Prove2me | Theorems.hex_0e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:01:56.759549+00:00
-- url     : https://prove2.me/theorems/0e758faa-f2e7-543f-9076-b5b2659a6cd4
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve norm Sq Sum one 36fc5092a34b: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve norm Sq Sum one 36fc5092a34b
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve norm Sq Sum one 36fc5092a34b construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve norm Sq Sum one 36fc5092a34b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L14-L15

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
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
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b (u : Fin 1 → ℂ) : normSqSum u = ‖u 0‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«normSqSum_one» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
