-- Prove2me | solution 1 for GlobalTheory.LTOmega.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:52.860165+00:00
-- url     : https://prove2.me/submissions/4fedcc12-65a2-49a2-966d-7f3936daa0f4

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
import Theorems.hex_84.hex_42.Thm_GlobalTheory_LTOmega_unique_lift
import Theorems.hex_08.hex_dd.Thm_GlobalTheory_LTOmega_exists_lift
import Theorems.hex_44.hex_a5.Thm_GlobalTheory_LTOmega_aeval_trunc
import Theorems.hex_4f.hex_45.Thm_GlobalTheory_LTOmega_trunc_comm
import Theorems.hex_4f.hex_45.Thm_GlobalTheory_LTOmega_fK_pos
import Theorems.hex_c6.hex_75.Thm_GlobalTheory_LTOmega_frobE_apply
import Theorems.hex_57.hex_fc.Thm_GlobalTheory_LTOmega_exists_not_mem
import Theorems.hex_8f.hex_26.Thm_GlobalTheory_LTOmega_thetaK_eq
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_a8.Thm_GlobalTheory_AcrisK_Ev_gal
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_AcrisK_Ev_subst
import Theorems.hex_88.hex_d1.Thm_GlobalTheory_AinfK_complete_single
import Theorems.hex_82.hex_e9.Thm_GlobalTheory_AinfK_dvd_frobq_sub
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_19.hex_1a.Thm_GlobalTheory_AinfK_gal_frobq
import Theorems.hex_58.hex_3e.Thm_GlobalTheory_AinfK_gal_inO
import Theorems.hex_31.hex_56.Thm_GlobalTheory_AinfK_red_eq_iff
import Theorems.hex_6d.hex_84.Thm_GlobalTheory_AinfK_red_gal
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_AinfK_red_surjective
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst
import Theorems.hex_e4.hex_0b.Thm_GlobalTheory_DiscEval_Tends_mul_left
import Theorems.hex_45.hex_3d.Thm_GlobalTheory_LTTilt_existsUnique_isTiltOf
import Theorems.hex_d0.hex_7d.Thm_GlobalTheory_LTTilt_isTiltOf_eval
import Theorems.hex_64.hex_de.Thm_GlobalTheory_LTTilt_natCast_mem_span_intToOC
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_LTTilt_ne_zero_of_isTiltOf
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_LTTilt_not_isUnit_of_isTiltOf
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_Per_AinfComplete_eq_zero_of_haus
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_Per_AinfComplete_nilpotent_of_not_isUnit
import Theorems.hex_d7.hex_d3.Thm_GlobalTheory_Per_AinfComplete_perfection_haus
import Theorems.hex_d1.hex_fb.Thm_GlobalTheory_Per_AinfComplete_perfection_isUnit
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_Per_AinfComplete_summ_of_precomplete
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_db.hex_94.Thm_P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Prism GlobalTheory.AinfK GlobalTheory.LTTilt GlobalTheory.PZ GlobalTheory.Per.AinfComplete
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {π : ↥(OL K)}
namespace GlobalTheory.LTOmega
theorem _root_.solution (hπ : Irreducible π) {v : ℕ → OC l} (h0 : v 0 = 0) (h1 : v 1 ≠ 0)
    (hv : ∀ n, intToOC K π * v (n + 1) + v (n + 1) ^ l ^ fK K = v n) :
    ∃ ω : AK K, ω ≠ 0 ∧ thetaK K ω = 0 ∧ frobq K ω = inO K π * ω + ω ^ l ^ fK K ∧
      ∀ (g : ↥(GK K)) (φ : PowerSeries ↥(OL K)),
        PowerSeries.C π * φ + φ ^ l ^ fK K =
          PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ l ^ fK K : PowerSeries ↥(OL K)) φ →
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i φ) * v n ^ i : OC l) : ℂ_[l]))
          ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l])) →
        ∀ n, ω ^ n ∣ gal K g ω - ∑ j ∈ Finset.range n, inO K (PowerSeries.coeff j φ) * ω ^ j := by
  have hl := natCast_mem_span_intToOC K hπ
  have hu := not_isUnit_intToOC K hπ
  obtain ⟨x, hx, -⟩ := existsUnique_isTiltOf (fK K) fK_pos (intToOC K π) hu hl v fun n =>
    Ideal.mem_span_singleton.2 ⟨-v (n + 1), by rw [← hv n]; ring⟩
  obtain ⟨m, hm⟩ := exists_not_mem hπ h1 hv
  have hx0 : x ≠ 0 := ne_zero_of_isTiltOf hl hx m hm
  have hxu : ¬ IsUnit x := not_isUnit_of_isTiltOf hl hu hx (by rw [h0]; exact zero_mem _)
  have := complete_pi hπ
  obtain ⟨x', rfl⟩ := red_surjective K x
  obtain ⟨ω, hωx, hω⟩ := exists_lift (dvd_l hπ) fK_pos (frobE K) (frobq_inO K π) (dvd_frobq_sub hπ) x'
  rw [← (red_eq_iff hπ _ _).2 hωx] at hx hx0 hxu
  rw [frobE_apply] at hω
  refine ⟨ω, fun h => hx0 (by rw [h, map_zero]), (thetaK_eq hπ hv hx hω).trans h0, hω, fun g φ hφ hg => ?_⟩
  have hc := complete_single hxu
  obtain ⟨y, hy⟩ := summ_of_precomplete ω fun j => inO K (PowerSeries.coeff j φ)
  simp only [Ideal.mem_span_singleton, mul_comm (ω ^ _)] at hy
  suffices gal K g ω = y by rwa [this]
  refine unique_lift (dvd_l hπ) (fK_pos (K := K)) (frobE K) (frobq_inO K π) ((red_eq_iff hπ _ _).1 ?_) ?_ ?_
  · have hn : IsNilpotent (Perfection.coeff (ModP (OC l) l) l 0 (red K ω)) :=
      nilpotent_of_not_isUnit l _ fun h => hxu (perfection_isUnit (p := l) _ h)
    refine sub_eq_zero.1 (perfection_haus (p := l) (R := ModP (OC l) l) hn (red K (gal K g ω) - red K y) fun n => ?_)
    have e1 := Ideal.mem_span_singleton.1 (isTiltOf_eval K hπ hx hx0 φ hg (isTiltOf_σF hx (g : GQ l)) n)
    have e2 := map_dvd (red K) (hy n)
    simp only [map_pow, map_sub, map_sum, map_mul] at e2
    have e3 := dvd_sub e1 e2
    rwa [sub_sub_sub_cancel_right, ← red_gal] at e3
  · rw [frobE_apply, ← gal_frobq, hω]
    simp only [map_add, map_mul, map_pow, gal_inO]
  · rw [frobE_apply]
    refine sub_eq_zero.1 (eq_zero_of_haus ω _ fun n => Ideal.mem_span_singleton.2 ?_)
    have hq : l ^ fK K ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have e0 := hy n
    rw [← aeval_trunc] at e0
    have e1 := map_dvd (frobq K) e0
    simp only [map_pow, map_sub] at e1
    rw [← Polynomial.aeval_algHom_apply (frobq K) ω] at e1
    simp only [hω] at e1
    have e2 := (pow_dvd_pow_of_dvd (dvd_add (dvd_mul_left ω (inO K π)) (dvd_pow_self ω hq)) n).trans e1
    have e3 := trunc_comm hq hφ n ω
    have e4 := e0.trans (sub_dvd_pow_sub_pow _ _ (l ^ fK K))
    convert dvd_sub (dvd_sub (dvd_sub e2 e3) e4) (e0.mul_left (inO K π)) using 1
    ring
end GlobalTheory.LTOmega
