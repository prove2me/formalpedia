-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.small_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:24.528855+00:00
-- url     : https://prove2.me/submissions/c53b944b-5bb3-4dfb-b833-5e56b4caaa75

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_MatrixGauge_IsBase_gp
import Theorems.hex_c7.hex_45.Thm_GlobalTheory_MatrixGauge_Small_subst
import Theorems.hex_c3.hex_84.Thm_GlobalTheory_MatrixGauge_isBase3
import Theorems.hex_07.hex_b4.Thm_GlobalTheory_MatrixGauge_gp_law
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_MatrixGauge_const_gauge
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_8a.hex_b0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_ev__a7884319006c
import Theorems.hex_98.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_addOf
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_17.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_pair_points
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_06.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_add
import Theorems.hex_fa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_sub
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_triple_points_zero_constant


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.MatrixGauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {B : FB R d O} {h : PS k 2 d} {m : ℕ}
namespace GlobalTheory.MatrixGauge
theorem _root_.solution (hh : B.IsCanonGauge k h) {P Q Q' : Pt k m d} (hP : IsBase R P) (hQ : IsBase R Q)
    (hQ' : IsBase R Q') :
    Small R (ev ![P, Q] h + ev ![P, Q'] h - ev ![P, addOf (B.FK k) Q Q'] h) := by
  have p0 : GP (pt k (n := 3) d 0) := gp_pt 0
  have p1 : GP (pt k (n := 3) d 1) := gp_pt 1
  have p2 : GP (pt k (n := 3) d 2) := gp_pt 2
  have c0 := pair_points_zero_constant p0 p1
  have c1 := pair_points_zero_constant p0 p2
  have c2 := pair_points_zero_constant p0 (gp_addOf _ (gp_law B) _ _ p1 p2)
  have w1 : constantCoeff B.ph2 = 1 := by
    rw [← gt_const_ev_eq _ (triple_points_zero_constant (gp_zero₂ (n := 2)) (gp_pt 0) (gp_pt 1)), B.cocycleRight_zero_fst, map_one]
  have key := Small.subst (isBase3 hP hQ hQ') ⟨by
    rw [map_sub, map_add, gt_const_ev_eq _ c0, gt_const_ev_eq _ c1, gt_const_ev_eq _ c2, const_gauge hh,
      add_zero, sub_self], _, w1, hh.ph2⟩
  have hV := triple_points_zero_constant hP.gp hQ.gp hQ'.gp
  rw [gt_ev_sub _ hV, gt_ev_add _ hV, gt_ev_ev' _ _ hV c0, gt_ev_ev' _ _ hV c1, gt_ev_ev' _ _ hV c2,
    eval_pair_points, eval_pair_points, eval_pair_points, evP_addOf _ hV _ _ _ p1 p2, evP_pt _ hV, evP_pt _ hV,
    evP_pt _ hV] at key
  exact key
end GlobalTheory.MatrixGauge
