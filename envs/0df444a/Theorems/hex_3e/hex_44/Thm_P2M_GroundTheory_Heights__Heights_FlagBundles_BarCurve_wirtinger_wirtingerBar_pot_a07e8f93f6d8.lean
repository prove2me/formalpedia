-- Prove2me | Theorems.hex_3e.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:41.954962+00:00
-- url     : https://prove2.me/theorems/3e448202-acc1-4de0-865a-f1cfa2cb3a0c
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger wirtinger Bar pot a07e8f93f6d8: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger wirtinger Bar pot a07e8f93f6d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger wirtinger Bar pot a07e8f93f6d8 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger wirtinger Bar pot a07e8f93f6d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L57-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L57-L82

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8 (z : Fin 1 → ℂ) (hz : normSqSum z < 1) :
    wirtinger (fun w => wirtingerBar
        (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 w) 0 z =
      ((2⁻¹ * ((1 - normSqSum z) ^ 2)⁻¹ : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«wirtinger_wirtingerBar_pot» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8
