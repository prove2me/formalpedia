-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:45:54.906456+00:00
-- url     : https://prove2.me/submissions/b43d4930-0914-49dc-8f62-d88679ea0233

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Theorems.hex_8c.hex_b3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isOpen_holo_preimage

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
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {A : FinHolAtlas e X} {N : Set X} (hN : IsOpen N) {q : X → ℂ} (hq : A.HoloOn N q) {x : X}
    (hx : x ∈ N) (h0 : q x ≠ 0) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ∃ G : X → ℂ, A.HoloOn W G ∧
      ∀ y ∈ W, Real.log ‖q y‖ = (G y).re := by
  have hq' : A.HoloOn N fun y => q y / q x := fun j w hw => (hq j w hw).div_const
  refine ⟨N ∩ (fun y => q y / q x) ⁻¹' Complex.slitPlane, isOpen_holo_preimage hN hq' Complex.isOpen_slitPlane,
    ⟨hx, by simp [h0]⟩, inter_subset_left, fun y => Complex.log (q y / q x) + (Real.log ‖q x‖ : ℝ),
    fun j w hw => ((hq' j w ⟨hw.1, hw.2.1⟩).clog hw.2.2).add analyticAt_const, fun y hy => ?_⟩
  have h1 : q y ≠ 0 := fun h => Complex.slitPlane_ne_zero hy.2 (by simp [h])
  rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h0)]
  ring
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
