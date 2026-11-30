-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.orbit_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:19.265441+00:00
-- url     : https://prove2.me/submissions/495a640f-c0e1-44b6-8401-0779e3ba1c97

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Theorems.hex_8c.hex_b3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isOpen_holo_preimage
import Theorems.hex_c0.hex_9b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_exists_log
import Theorems.hex_1e.hex_21.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_log_h_orbit
import Theorems.hex_36.hex_aa.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_ne_zero_so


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} (L : HermLine ι) {N : Set X}
    (hN : IsOpen N) {lam mu : X → (Σ k, ι k) → ℂ} (hl : ∀ p, A.HoloOn N fun y => lam y p)
    (hm : ∀ p, A.HoloOn N fun y => mu y p) (hnz : ∀ y ∈ N, ∀ k, ∃ i, mu y ⟨k, i⟩ ≠ 0)
    (hso : ∀ y ∈ N, SameOrbit (lam y) (mu y)) {x : X} (hx : x ∈ N) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ∃ G : X → ℂ, A.HoloOn W G ∧
      ∀ y ∈ W, Real.log (L.h (lam y)) - Real.log (L.h (mu y)) = (G y).re := by
  choose p hp using hnz x hx
  have hN' : IsOpen (N ∩ ⋂ k, (N ∩ (fun y => mu y ⟨k, p k⟩) ⁻¹' {0}ᶜ)) :=
    hN.inter (isOpen_iInter_of_finite fun k => isOpen_holo_preimage hN (hm _) isOpen_compl_singleton)
  have hne : ∀ y ∈ N ∩ ⋂ k, (N ∩ (fun y => mu y ⟨k, p k⟩) ⁻¹' {0}ᶜ), ∀ k, mu y ⟨k, p k⟩ ≠ 0 :=
    fun y hy k => (mem_iInter.mp hy.2 k).2
  obtain ⟨W, hW, hxW, hWN, G, hG, hE⟩ := exists_log (A := A) hN'
    (q := fun y => ∏ k, (lam y ⟨k, p k⟩ / mu y ⟨k, p k⟩) ^ L.a k) (x := x)
    (fun j w hw => Finset.analyticAt_fun_prod _ fun k _ =>
      ((hl ⟨k, p k⟩ j w ⟨hw.1, hw.2.1⟩).fun_div (hm ⟨k, p k⟩ j w ⟨hw.1, hw.2.1⟩) (hne _ hw.2 k)).fun_zpow
        (div_ne_zero ((ne_zero_so (hso _ hw.2.1) _).mpr (hne _ hw.2 k)) (hne _ hw.2 k)))
    ⟨hx, mem_iInter.mpr fun k => ⟨hx, hp k⟩⟩
    (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (div_ne_zero ((ne_zero_so (hso _ hx) _).mpr (hp k)) (hp k)))
  refine ⟨W, hW, hxW, fun y hy => (hWN hy).1, G, hG, fun y hy => ?_⟩
  rw [← hE y hy]
  obtain ⟨c, hc, h⟩ := hso y (hWN hy).1
  rw [h, log_h_orbit L hc (hnz y (hWN hy).1)]
  simp only [fun k => mul_div_cancel_right₀ (c k) (hne y (hWN hy) k)]
  ring
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
