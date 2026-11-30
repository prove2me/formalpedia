-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isClosed_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:19.363384+00:00
-- url     : https://prove2.me/submissions/f9d4de76-98c3-40ae-93e2-03e5ad553f81

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Theorems.hex_17.hex_48.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_minors_congr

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
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : X → Set X}
    {lam : X → X → (Σ k, ι k) → ℂ} {V : Y → Set Y} {mu : Y → Y → (Σ k, ι k) → ℂ}
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) (hl : ∀ x p, ContinuousAt (fun y => lam x y p) x)
    (hlc : ∀ x x', ∀ w ∈ U x ∩ U x', SameOrbit (lam x w) (lam x' w))
    (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x) (hm : ∀ x p, ContinuousAt (fun y => mu x y p) x)
    (hmc : ∀ x x', ∀ w ∈ V x ∩ V x', SameOrbit (mu x w) (mu x' w)) :
    IsClosed {q : X × Y | Minors (lam q.1 q.1) (mu q.2 q.2)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ h
  simp only [mem_compl_iff, mem_setOf_eq, Minors, not_forall] at h
  obtain ⟨k, i, j, h⟩ := h
  have c1 : ∀ p, ContinuousAt (fun q : X × Y => lam x q.1 p) (x, y) := fun p =>
    ContinuousAt.comp (g := fun y => lam x y p) (hl x p) continuousAt_fst
  have c2 : ∀ p, ContinuousAt (fun q : X × Y => mu y q.2 p) (x, y) := fun p =>
    ContinuousAt.comp (g := fun w => mu y w p) (hm y p) continuousAt_snd
  have c3 := (((c1 ⟨k, i⟩).mul (c2 ⟨k, j⟩)).sub ((c1 ⟨k, j⟩).mul (c2 ⟨k, i⟩))).eventually_ne (y := 0)
    (sub_ne_zero.mpr h)
  filter_upwards [c3, prod_mem_nhds ((hU x).1.mem_nhds (hU x).2) ((hV y).1.mem_nhds (hV y).2)] with q h1 h2 h3
  exact h1 (sub_eq_zero.mpr (minors_congr (hlc x q.1 q.1 ⟨h2.1, (hU _).2⟩) (hmc y q.2 q.2 ⟨h2.2, (hV _).2⟩) h3 k i j))
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
