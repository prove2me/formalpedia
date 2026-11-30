-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.d_act_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:36:57.742672+00:00
-- url     : https://prove2.me/submissions/5c7c9dd8-31e7-4403-ab55-d627d0d8d3af

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_a2.hex_a1.Thm_PositivityTheory_HtPt_Cb_ev_at_zero
import Theorems.hex_3a.hex_87.Thm_PositivityTheory_HtPt_Cb_dcomp_ne
import Theorems.hex_a6.hex_65.Thm_PositivityTheory_HtPt_Cb_dcomp_eq
import Theorems.hex_e3.hex_29.Thm_PositivityTheory_HtPt_Cb_jac_cancel
import Theorems.hex_04.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ev_pt_self
import Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv
import Theorems.hex_fe.hex_11.Thm_PositivityTheory_HtPt_Cb_d1
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_6b.hex_e0.Thm_PositivityTheory_HtPt_Cb_eval_points_two
import Theorems.hex_d4.hex_e5.Thm_PositivityTheory_HtPt_Cb_lin_act_nat
import Theorems.hex_29.hex_eb.Thm_PositivityTheory_HtPt_Cb_p_add_zero
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}
variable {O : Type} [CommRing O]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (p : ℕ) [CharP R p] {G : FGLaw R d} (A : OAct O G) (i j : Fin d) :
    pderiv R ((0 : Fin 1), j) (A.act (p : O) i) = 0 := by
  have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
  have hp0 : ∀ e k : Fin d, coeff (Finsupp.single ((0 : Fin 1), k) 1) (A.act (p : O) e) = 0 := by
    intro e k
    have h1 := congrFun (congrFun (lin_act_nat A p) e) k
    simp only [lin] at h1
    rw [h1]
    simp [Matrix.one_apply, CharP.cast_eq_zero]
  refine jac_cancel G (Z_pt (R := R) (d := d) (n := 1) 0)
    (fun c => pderiv R ((0 : Fin 1), c) (A.act (p : O) i)) (fun k => ?_) j
  have L : ev ![pt R d 0, (0 : Pt R 1 d)]
      (pderiv R ((1 : Fin 2), k) (comp1 (A.act (p : O)) (G.add (pt R d 0) (pt R d 1)) i)) =
      ∑ c, pderiv R ((0 : Fin 1), c) (A.act (p : O) i) *
        ev ![pt R d 0, (0 : Pt R 1 d)] (pderiv R ((1 : Fin 2), k) (G.F c)) := by
    show ev _ (pderiv R _ (ev ![G.add (pt R d 0) (pt R d 1)] (A.act (p : O) i))) = _
    rw [d1 (Z_add G (Z_pt 0) (Z_pt 1)), evsum hb]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [evm hb, ev1 hb (Z_add G (Z_pt 0) (Z_pt 1)), ep_add G hb (Z_pt 0) (Z_pt 1), ep_pt hb, ep_pt hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, p_add_zero G (Z_pt 0)]
    congr 1
    · exact ev_pt_self _ (fun l => by fin_cases l; rfl) _
    · show ev _ (pderiv R _ (ev ![pt R d 0, pt R d 1] (G.F c))) = _
      rw [eval_points_two]
  have Rt : ev ![pt R d 0, (0 : Pt R 1 d)]
      (pderiv R ((1 : Fin 2), k) (G.add (comp1 (A.act (p : O)) (pt R d 0))
        (comp1 (A.act (p : O)) (pt R d 1)) i)) = 0 := by
    show ev _ (pderiv R _ (ev ![comp1 (A.act (p : O)) (pt R d 0), comp1 (A.act (p : O)) (pt R d 1)]
      (G.F i))) = 0
    rw [d2 (Z_comp1 (Z_act A _) (Z_pt 0)) (Z_comp1 (Z_act A _) (Z_pt 1))]
    simp only [dcomp_ne (show (0 : Fin 2) ≠ 1 by decide), dcomp_eq, mul_zero, Finset.sum_const_zero,
      zero_add, evsum hb, evm hb]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [ev1 hb (Z_pt 1), ep_pt hb]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, ev_at_zero, cc_pderiv,
      hp0, map_zero, mul_zero]
  have e := congrArg (fun F : Pt R 2 d => ev ![pt R d 0, (0 : Pt R 1 d)]
    (pderiv R ((1 : Fin 2), k) (F i))) (A.hom (p : O))
  rw [L, Rt] at e
  exact e
end PositivityTheory.HtPt.Cb
