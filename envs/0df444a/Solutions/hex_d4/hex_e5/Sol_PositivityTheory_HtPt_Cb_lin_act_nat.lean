-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.lin_act_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:37.068139+00:00
-- url     : https://prove2.me/submissions/5e132f7e-8975-4111-a19a-002fbfc4e740

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_3c.hex_cd.Thm_PositivityTheory_HtPt_Cb_add_act
import Theorems.hex_02.hex_99.Thm_PositivityTheory_HtPt_Cb_lin_add
import Theorems.hex_44.hex_ed.Thm_PositivityTheory_HtPt_Cb_lin_act_zero
import Theorems.hex_ca.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_lin_pt_eq_one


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
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (k : ℕ) : lin (A.act (k : O)) 1 = k • (1 : Matrix (Fin d) (Fin d) R) := by
  induction k with
  | zero => simpa using lin_act_zero A
  | succ k ih => rw [Nat.cast_succ, A.add_act, lin_add G (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)) (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)), ih, A.one_act, lin_pt_eq_one, succ_nsmul]
end PositivityTheory.HtPt.Cb
