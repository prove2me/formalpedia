-- Prove2me | Theorems.hex_47.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:53.572652+00:00
-- url     : https://prove2.me/theorems/470d354c-d1ef-4618-93a0-d18d32d0a1cc
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger Bar pot 603eb0800715: P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger Bar pot 603eb0800715
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger Bar pot 603eb0800715 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Bar Curve wirtinger Bar pot 603eb0800715 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBarCurveForm.lean#L26-L37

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715 (u : Fin 1 → ℂ) (hu : normSqSum u < 1) :
    wirtingerBar (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 u =
      ((2⁻¹ * (1 - normSqSum u)⁻¹ : ℝ) : ℂ) * u 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«BarCurve».«wirtingerBar_pot» := P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715
