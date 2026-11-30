-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.tendsto_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:58.62037+00:00
-- url     : https://prove2.me/submissions/cbe14ff1-c568-4cf4-8d65-b66b3b153ab0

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
theorem _root_.solution (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {x : X} (hx : x ∈ ψ.source) :
    Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := ψ.tendsto_symm hx
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
