-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.gt_ev_sub
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T12:44:39.144008+00:00
-- url     : https://prove2.me/submissions/a14e40a7-a713-4b23-a46a-17d2a1c60e9c

import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Theorems.hex_31.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_hasSubst
import Theorems.hex_06.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Finsupp
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable {k : Type} [CommRing k] {d : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
theorem _root_.solution {m n : ℕ} (a : Fin m → Pt k n d) (ha : ∀ j, GP (a j)) (f g : PS k m d) :
    ev a (f - g) = ev a f - ev a g := by
  first
    | exact MvPowerSeries.subst_sub (gt_hasSubst a ha) f g
    | rw [eq_sub_iff_add_eq, ← gt_ev_add a ha, sub_add_cancel]
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
