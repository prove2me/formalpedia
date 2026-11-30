-- Prove2me | Theorems.hex_0f.hex_95.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_trans
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.so_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:08.594791+00:00
-- url     : https://prove2.me/theorems/0f956796-fad9-45a6-b1f2-3841ff38b28e
-- title:
--   Holomorphic Minor Charts: so trans
-- statement:
--   The Holomorphic Minor Charts construction uses the so trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L104-L107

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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.so_trans {a b c : (Σ k, ι k) → ℂ} (h1 : SameOrbit a b) (h2 : SameOrbit b c) : SameOrbit a c := by sorry
