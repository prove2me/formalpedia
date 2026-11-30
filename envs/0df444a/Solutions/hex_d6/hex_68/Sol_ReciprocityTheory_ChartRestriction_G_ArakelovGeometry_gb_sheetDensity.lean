-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_sheetDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:11:50.387088+00:00
-- url     : https://prove2.me/submissions/d5b412c9-e4f9-426c-be46-eb17f3309aad

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_88.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbPsi_segre
import Theorems.hex_71.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_mcPts_eq
import Theorems.hex_00.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_sum_cons
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_a3.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_congr_of_eventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} {m : ConeMetric ℂ (Ix κ)}
    (hFS : IsPullFS x e m) {y : Fin D → ℂ} {w : ((k : Unit) → GlobalTheory κ k) → ℂ}
    (h : ∃ γ, IsSheet (coordIdeal ℤ x) (gbPsi e) y w γ) :
    sheetDensity (coordIdeal ℤ x) (gbPsi e) (purePot m D) (fun _ => 1) y w =
      maDensity (fun _ : Fin D => gbPot) y := by
  have hs := h.choose_spec
  unfold sheetDensity
  rw [dif_pos h]
  simp only [one_mul]
  apply maDensity_congr_of_eventuallyEq
  intro j
  filter_upwards [hs.2] with y' hy'
  obtain ⟨-, hmem, hΨ⟩ := hy'
  rw [gb_mcPts_eq] at hmem
  rw [gbPsi_segre] at hΨ
  simp only [purePot, gbPot]
  rw [hFS _ hmem, ← gb_sum_cons y']
  congr 2
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← congrFun hΨ k]
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
