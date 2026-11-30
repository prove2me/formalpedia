-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.p_add_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:09:38.434277+00:00
-- url     : https://prove2.me/submissions/92a43db7-d7c1-4b7b-9678-fba713adc2d0

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable (G : FGLaw R d) {x y z : Pt R n d}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (hx : Z x) (hy : Z y) : G.add x y = G.add y x := by
  funext i
  have := congrArg (ev ![x, y]) (G.comm i)
  (simp (disch := (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)) only [evm, eva, evz, evsum, evprod, evpow, ev_one, ev1, ev2, ev3, ep_pt, ep_zero, ep_add, ep_comp1, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at this)
  exact this.symm
end PositivityTheory.HtPt.Cb
