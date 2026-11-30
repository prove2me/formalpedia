-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:50.077736+00:00
-- url     : https://prove2.me/submissions/f1a3599b-8457-4c7c-85ae-f7bca49dd642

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
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {A : FinHolAtlas e X} {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) (j : Fin A.n) {x : X}
    (hj : x ∈ (A.chart j).source) (hx : x ∈ U) : AnalyticAt ℂ (g ∘ (A.chart j).symm) (A.chart j x) :=
  hg j _ ⟨(A.chart j).map_source hj, by rwa [Set.mem_preimage, (A.chart j).left_inv hj]⟩
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
