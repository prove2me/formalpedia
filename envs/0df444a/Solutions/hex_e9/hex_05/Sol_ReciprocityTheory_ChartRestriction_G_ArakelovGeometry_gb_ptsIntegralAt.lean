-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_ptsIntegralAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:09.4086+00:00
-- url     : https://prove2.me/submissions/0240ba0f-5973-4e7a-b7e4-f060d715236d

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_9b.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_integrand_ae
import Theorems.hex_f0.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_integral_maDensity_gbPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} {m : ConeMetric ℂ (Ix κ)}
    (hfr : IsProjFrame x e) (hFS : IsPullFS x e m) :
    ptsIntegralAt (coordIdeal ℤ x) (gbPsi e) (purePot m D) (fun _ => 1) = projDeg x e := by
  unfold ptsIntegralAt
  rw [integral_congr_ae (gb_integrand_ae hfr hFS)]
  first
  | rw [integral_const_mul, integral_maDensity_gbPot, mul_one]
  | rw [integral_mul_left, integral_maDensity_gbPot, mul_one]
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
