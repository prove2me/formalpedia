-- Prove2me | solution 1 for GlobalTheory.TransUnit.IotaLaw.iota_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:12.199955+00:00
-- url     : https://prove2.me/submissions/bf1a80c2-4537-414e-a14b-030f97e32652

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
import Theorems.hex_6c.hex_68.Thm_GlobalTheory_TransUnit_IotaLaw_compV_of
import Theorems.hex_e1.hex_75.Thm_GlobalTheory_TransUnit_IotaLaw_constantCoeff_act_eq_zero
import Theorems.hex_ae.hex_60.Thm_GlobalTheory_TransUnit_IotaLaw_constantCoeff_inv_eq_zero
import Theorems.hex_00.hex_93.Thm_GlobalTheory_TransUnit_IotaLaw_mp_zero
import Theorems.hex_e5.hex_9e.Thm_GlobalTheory_TransUnit_IotaLaw_ev_zero_zero_gp_eq_one_of_ev_zero_pt_pt_eq_one
import Theorems.hex_a7.hex_ea.Thm_GlobalTheory_TransUnit_IotaLaw_canonicalGauge_eval_zero_right
import Theorems.hex_c7.hex_07.Thm_GlobalTheory_TransUnit_IotaLaw_canonicalGauge_first_partial_law_in_field
import Theorems.hex_b1.hex_62.Thm_GlobalTheory_TransUnit_IotaLaw_canonicalGauge_second_partial_law_in_field
import Theorems.hex_2e.hex_ab.Thm_Formalism_FrobeniusOrbits_Galois_one_val
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_89.hex_e4.Thm_GlobalTheory_PlaceInt_ThetaInt_cc_gauge
import Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_hL
import Theorems.hex_54.hex_94.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_pt
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_TransUnit_Sm_act_val
import Theorems.hex_c0.hex_ac.Thm_GlobalTheory_TransUnit_Sm_inv_val
import Theorems.hex_5a.hex_5e.Thm_GlobalTheory_TransUnit_Sm_one_val
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_26.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_pt_self
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
namespace GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
variable (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
private theorem eq_of_toK_eq_of_injective (hi : Function.Injective (algebraMap V K)) {m : ℕ} (a b : PS V m d)
    (hab : FB.toK K a = FB.toK K b) : a = b := by
  unfold FB.toK at hab
  refine MvPowerSeries.ext fun k => ?_
  have e := congrArg (MvPowerSeries.coeff k) hab
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at e
  exact hi e
end GlobalTheory.TransUnit.IotaLaw
namespace GlobalTheory.TransUnit
end GlobalTheory.TransUnit
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
variable (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
namespace GlobalTheory.TransUnit.IotaLaw
theorem _root_.solution (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h) (w0 : O)
    (p₁ p₂ : (PS V 3 d)ˣ) (e₁ : p₁.val = B.ph1) (e₂ : p₂.val = B.ph2) (jo : PS V 1 d) (hj : IsIota B K h w0 jo) :
    jo = (quadN (u3 p₁) (u3 p₂) (Sm.act B w0) (Sm.gen B (0 : Fin 1))).val := by
  unfold IsIota at hj
  set g : Sm B 1 := Sm.gen B 0 with hgdef
  have hg : GP g.1 := gp_pt 0
  have hgi : GP (g⁻¹).1 := constantCoeff_inv_eq_zero g hg
  have hwg : GP (Sm.act B w0 g).1 := constantCoeff_act_eq_zero w0 g hg
  have hwgi : GP ((Sm.act B w0 g)⁻¹).1 := constantCoeff_inv_eq_zero _ hwg
  have hc : MvPowerSeries.constantCoeff h = 0 := cc_gauge (K := K) (B := B) hh
  have c2 : ∀ a b : Pt K 1 d, GP a → GP b → MvPowerSeries.constantCoeff (ev ![a, b] h) = 0 := fun a b ha hb => by
    rw [gt_const_ev_eq _ (pair_points_zero_constant ha hb), hc]
  have hL1 : B.hL K h w0 = ev ![mp K g.1, mp K (Sm.act B w0 g).1] h := by
    have e := ev_hL K B h w0 g.1 hg
    rw [Sm.act_val, compV_of _ g hg, ← e, show mp K g.1 = pt K (n := 1) d 0 from mp_pt K 0, gt_ev_pt_self]
  have ha : mp K (g⁻¹).1 = B.actK K (-1) := by
    rw [Sm.inv_val, compV_of _ g hg]
    show mp K (comp1 (B.A.act (-1)) (pt V (n := 1) d 0)) = _
    rw [gt_comp1_pt_right]
    rfl
  have hL2 : ev ![B.actK K (-1)] (B.hL K h w0) = ev ![mp K (g⁻¹).1, mp K ((Sm.act B w0 g)⁻¹).1] h := by
    rw [← ha, ev_hL K B h w0 (g⁻¹).1 hgi, ← map_inv (Sm.act B w0) g, Sm.act_val, compV_of _ _ hgi]
  have key : jo * (u3 p₁ g g⁻¹ (Sm.act B w0 g)).val = (u3 p₂ g⁻¹ (Sm.act B w0 g) (Sm.act B w0 g)⁻¹).val := by
    apply eq_of_toK_eq_of_injective K hi
    have hm : ∀ a b : PS V 1 d, FB.toK K (a * b) = FB.toK K a * FB.toK K b := fun a b => by
      unfold FB.toK
      exact map_mul _ _ _
    rw [hm, hj]
    unfold u3
    rw [evU_val, evU_val, e₁, e₂, canonicalGauge_first_partial_law_in_field K hh g g⁻¹ _ hg hgi hwg, canonicalGauge_second_partial_law_in_field K hh g⁻¹ _ _ hgi hwg hwgi,
      mul_inv_cancel, mul_inv_cancel, Sm.one_val, mp_zero K, ev_zero_zero_gp_eq_one_of_ev_zero_pt_pt_eq_one K hh _ (constantCoeff_baseChange_eq_zero K hwg),
      canonicalGauge_eval_zero_right K hh _ (constantCoeff_baseChange_eq_zero K hgi), hL2, hL1]
    have cA := c2 _ _ (constantCoeff_baseChange_eq_zero K hgi) (constantCoeff_baseChange_eq_zero K hwgi)
    have cB := c2 _ _ (constantCoeff_baseChange_eq_zero K hg) (constantCoeff_baseChange_eq_zero K hwg)
    have cQ := c2 _ _ (constantCoeff_baseChange_eq_zero K hgi) (constantCoeff_baseChange_eq_zero K hwg)
    rw [← gt_expS_add]
    · congr 1
      ring
    · simp [cA, cB]
    · simp [cB, cQ]
  unfold quadN
  rw [div_eq_mul_inv, Units.val_mul, ← key, _root_.mul_assoc, Units.mul_inv, _root_.mul_one]
end GlobalTheory.TransUnit.IotaLaw
