-- Prove2me | Theorems.hex_2a.hex_4b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_continuousAt_of_closed_rel
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.continuousAt_of_closed_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:10:11.181441+00:00
-- url     : https://prove2.me/theorems/2a4beee1-d09c-5d4b-a8ae-eb6ca69871a6
-- title:
--   Holomorphic Minor Charts: continuous At of closed rel
-- statement:
--   The Holomorphic Minor Charts construction uses the continuous At of closed rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L47-L60

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.continuousAt_of_closed_rel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    {Γ : Set (X × Y)} (hΓ : IsClosed Γ) {ρ : Y → X} (hρ : ∀ y, (ρ y, y) ∈ Γ) {y₀ : Y}
    (h₀ : ∀ x, (x, y₀) ∈ Γ → x = ρ y₀) : ContinuousAt ρ y₀ := by sorry
