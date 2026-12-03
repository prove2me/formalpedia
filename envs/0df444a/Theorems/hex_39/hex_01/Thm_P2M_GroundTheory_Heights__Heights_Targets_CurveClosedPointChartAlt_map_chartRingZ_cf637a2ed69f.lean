-- Prove2me | Theorems.hex_39.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_map_chartRingZ_cf637a2ed69f
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_map_chartRingZ_cf637a2ed69f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:43.97568+00:00
-- url     : https://prove2.me/theorems/39018ec7-759f-5a2c-935b-d399521fe6a9
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt map chart Ring Z cf637a2ed69f: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt map chart Ring Z cf637a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt map chart Ring Z cf637a2ed69f construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt map chart Ring Z cf637a2ed69f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L54-L60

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_map_chartRingZ_cf637a2ed69f (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) (g : ∀ k, ι k) (hg : ∀ k, y ⟨k, g k⟩ ≠ 0) :
    (chartRingZ (pt y f) (fun _ ↦ g)).map (algebraMap (fld y f) Ω).toIntAlgHom = chartRingZ y g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«map_chartRingZ» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_map_chartRingZ_cf637a2ed69f
