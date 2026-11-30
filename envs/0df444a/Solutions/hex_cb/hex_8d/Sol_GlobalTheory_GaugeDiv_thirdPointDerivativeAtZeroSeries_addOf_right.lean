-- Prove2me | solution 1 for GlobalTheory.GaugeDiv.thirdPointDerivativeAtZeroSeries_addOf_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:58:32.662166+00:00
-- url     : https://prove2.me/submissions/05524950-f42e-41e9-b4d8-587caa1f0ab1

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_c6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ThirdPointDerivativeAtZeroSeriesMemIntegral
import Theorems.hex_41.hex_46.Thm_GlobalTheory_GaugeDiv_ev_formalSecondPointDerivative
import Theorems.hex_f6.hex_ab.Thm_GlobalTheory_GaugeDiv_down_addOf
import Theorems.hex_0d.hex_e9.Thm_GlobalTheory_GaugeDiv_ev_pts
import Theorems.hex_35.hex_be.Thm_GlobalTheory_QuadDeriv_down_up
import Theorems.hex_bf.hex_e5.Thm_GlobalTheory_QuadDeriv_dz_right
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_QuadDeriv_ev_pderiv_ev
import Theorems.hex_4c.hex_a3.Thm_GlobalTheory_QuadDeriv_hDown
import Theorems.hex_fd.hex_42.Thm_GlobalTheory_QuadDeriv_pderiv_up
import Theorems.hex_c9.hex_de.Thm_P2M_GlobalTheory_QuadDeriv_constantCoeff_up_eq_zero__83ee02ec8fbc
import Theorems.hex_17.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_pair_points
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_1b.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_zero
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeDiv
variable {R k : Type} [CommRing R] [CommRing k] {φ : R →+* k} {d : ℕ}
namespace GlobalTheory.GaugeDiv
theorem _root_.solution {F : Pt k 2 d} (hF : GP F) (hU : evP (n := 1) ![pt k d 0, 0] F = pt k d 0)
    (v : Fin d → k) (g : PS k 2 d) :
    dz3 v (ev ![up (pt k d 0), addOf F (up (pt k d 1)) (pt k d 2)] g) = DD F 1 v g := by
  have hA := pair_points_zero_constant (constantCoeff_up_eq_zero₂ (gp_pt 0))
    (gp_addOf F hF _ _ (constantCoeff_up_eq_zero₂ (gp_pt (k := k) (d := d) 1)) (gp_pt 2))
  simp only [dz3, DD, ev_pderiv_ev _ hDown _ hA, Fin.sum_univ_two, eval_pair_points, down_up, down_addOf hU,
    Matrix.cons_val_zero, Matrix.cons_val_one, pderiv_up, gt_ev_zero _ hDown, mul_zero,
    Finset.sum_const_zero, zero_add, ev_pts, addOf, dz_right _ _ (gp_pt 1),
    ev_formalSecondPointDerivative _ (gp_pt 1), Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
end GlobalTheory.GaugeDiv
