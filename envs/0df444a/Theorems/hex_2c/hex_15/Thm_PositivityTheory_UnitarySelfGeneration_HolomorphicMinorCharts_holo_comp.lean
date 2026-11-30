-- Prove2me | Theorems.hex_2c.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_comp
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:29.151146+00:00
-- url     : https://prove2.me/theorems/2c155eec-e084-40be-a902-e3c4089dbef0
-- title:
--   Holomorphic Minor Charts: holo comp
-- statement:
--   The Holomorphic Minor Charts construction uses the holo comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L16-L28

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
set_option linter.unusedSectionVars false
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {ρ : Y → X} {N : Set Y} {V : Set X} {g : X → ℂ}
    (hg : A.HoloOn V g) (hN : ∀ y ∈ N, ρ y ∈ V) (hc : ∀ y ∈ N, ContinuousAt ρ y)
    (ha : ∀ y ∈ N, ∀ j k, y ∈ (B.chart j).source → ρ y ∈ (A.chart k).source →
      AnalyticAt ℂ (A.chart k ∘ ρ ∘ (B.chart j).symm) (B.chart j y)) : B.HoloOn N fun y => g (ρ y) := by sorry
