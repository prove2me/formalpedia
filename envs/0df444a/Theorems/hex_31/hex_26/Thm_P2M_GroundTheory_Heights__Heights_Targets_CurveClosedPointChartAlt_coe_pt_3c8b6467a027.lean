-- Prove2me | Theorems.hex_31.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_3c8b6467a027
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_3c8b6467a027
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:42.452806+00:00
-- url     : https://prove2.me/theorems/3126c370-d6d5-5c0a-abd0-b3ef102d8fff
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt 3c8b6467a027: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt 3c8b6467a027
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt 3c8b6467a027 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt 3c8b6467a027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L26-L27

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_3c8b6467a027 (q : Σ _ : Unit, ∀ k, ι k) :
    ((pt y f q : fld y f) : Ω) = SegreChart.segre y q / SegreChart.segre y ⟨(), f⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«coe_pt» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_3c8b6467a027
