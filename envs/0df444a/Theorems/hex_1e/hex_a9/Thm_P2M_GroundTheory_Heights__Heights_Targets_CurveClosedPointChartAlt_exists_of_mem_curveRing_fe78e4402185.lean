-- Prove2me | Theorems.hex_1e.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_exists_of_mem_curveRing_fe78e4402185
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_exists_of_mem_curveRing_fe78e4402185
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:02:34.335572+00:00
-- url     : https://prove2.me/theorems/1ea93da1-ccd4-5ef3-91e5-6ba5676d58dc
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt exists of mem curve Ring fe78e4402185: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt exists of mem c
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt exists of mem curve Ring fe78e4402185 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt exists of mem curve Ring fe78e4402185 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L77-L82

import Mathlib
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
import Definitions.hex_3c.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointChart
import Definitions.hex_14.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointUnitSection
import Definitions.hex_81.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveClosedPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω] (y : (Σ k, ι k) → Ω) (f : ∀ k, ι k)
variable {y f}

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_exists_of_mem_curveRing_fe78e4402185 (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) {b : Ω} (hb : b ∈ curveRing y) :
    ∃ x : fld y f, (x : Ω) = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«exists_of_mem_curveRing» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_exists_of_mem_curveRing_fe78e4402185
