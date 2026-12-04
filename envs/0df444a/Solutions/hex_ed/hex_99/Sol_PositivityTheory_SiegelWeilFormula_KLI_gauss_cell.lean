-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.gauss_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:19:44.785487+00:00
-- url     : https://prove2.me/submissions/22eab408-b0c2-40b2-9c1f-16c754d58a6e

import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Definitions.hex_3f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_GaussSec
import Definitions.hex_90.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_VacUnique
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_ba.hex_76.Thm_PositivityTheory_SiegelWeilFormula_KLI_gramX_tr_g
import Theorems.hex_f4.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_jG
import Theorems.hex_70.hex_3f.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_mul
import Theorems.hex_23.hex_55.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_nG
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
private theorem star_mulVec_dotProduct_mulVec_conj (U M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    star (U *ᵥ y) ⬝ᵥ (M *ᵥ (U *ᵥ y)) = star y ⬝ᵥ ((star U * M * U) *ᵥ y) := by
  simp [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec,
    Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
private theorem integral_comp_unitary_mulVec (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : ∫ y, f (U *ᵥ y) = ∫ v, f v := by
  have hn : Complex.normSq U.det = 1 := by
    have h := Matrix.det_of_mem_unitary hU
    have h2 : star U.det * U.det = 1 := Unitary.star_mul_self_of_mem h
    have h3 : ((Complex.normSq U.det : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact h2
    exact_mod_cast h3
  have hsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUs : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun v => star U *ᵥ v
      left_inv := fun y => by simp [Matrix.mulVec_mulVec, hsU]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, hUs]
      measurable_toFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
      measurable_invFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable }
  let L : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (Matrix.toLin' U).restrictScalars ℝ
  have hdet : LinearMap.det L = 1 := by
    simp only [L]
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, hn]
  have hmap : MeasureTheory.Measure.map (⇑e) MeasureTheory.volume = MeasureTheory.volume := by
    have he : (⇑e) = ⇑L := by
      funext y
      rfl
    rw [he, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  have h := MeasureTheory.integral_map_equiv (μ := MeasureTheory.volume) e f
  rw [hmap] at h
  exact h.symm
private theorem star_dotProduct_diagonal_mulVec_eq_sum (d y : Fin n → ℂ) :
    star y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = ∑ k, d k * ((‖y k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring
private theorem integral_cexp_diagonal_eq_prod_pi_div (d : Fin n → ℂ) (hd : ∀ k, 0 < (-d k).re) :
    ∫ y : Fin n → ℂ, Complex.exp (∑ k, d k * ((‖y k‖ ^ 2 : ℝ) : ℂ)) = ∏ k, (Real.pi : ℂ) / (-d k) := by
  simp_rw [Complex.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun k (z : ℂ) => Complex.exp (d k * ((‖z‖ ^ 2 : ℝ) : ℂ)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hf : (fun z : ℂ => Complex.exp (d k * ((‖z‖ ^ 2 : ℝ) : ℂ))) =
      fun z : ℂ => Complex.exp (-(-d k) * (‖z‖ : ℂ) ^ 2) := by
    funext z
    push_cast
    ring_nf
  rw [hf, GaussianFourier.integral_cexp_neg_mul_sq_norm (hd k)]
  simp
private theorem integral_cexp_quadratic_mul_det_neg_eq_pi_pow (M U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) (hd : ∀ k, 0 < (-d k).re) (hM : star U * M * U = Matrix.diagonal d) :
    (∫ v : Fin n → ℂ, Complex.exp (star v ⬝ᵥ (M *ᵥ v))) * (-M).det = (Real.pi : ℂ) ^ n := by
  rw [← integral_comp_unitary_mulVec U hU]
  simp only [star_mulVec_dotProduct_mulVec_conj, hM, star_dotProduct_diagonal_mulVec_eq_sum]
  rw [integral_cexp_diagonal_eq_prod_pi_div d hd]
  have hsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdet : (-M).det = ∏ k, (-d k) := by
    have h1 : (star U * (-M) * U).det = (-M).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (star U).det, mul_assoc, ← Matrix.det_mul, hsU,
        Matrix.det_one, mul_one]
    have h2 : -Matrix.diagonal d = Matrix.diagonal (fun k => -d k) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [← h1, Matrix.mul_neg, Matrix.neg_mul, hM, h2, Matrix.det_diagonal]
  rw [hdet, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun k _ => div_mul_cancel₀ (Real.pi : ℂ) (fun h => by
    have := hd k
    rw [h] at this
    simp at this)]
  simp
private theorem evX_one_mul_gs_mul_cexp_eq_prod (b : Matrix (Fin n) (Fin n) ℂ) (c t : ℝ) (x : Fin m → Fin n → ℂ) :
    evX (1 : PX m n) x * gs c x * Complex.exp (Complex.I * ↑t * (b * gramX (fun _ : Fin m => true) x).trace)
      = ∏ a, Complex.exp (star (x a) ⬝ᵥ
          ((-(c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (Complex.I * (t : ℂ)) • bᵀ) *ᵥ x a)) := by
  have hn : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := by
    intro z
    have := Complex.normSq_eq_norm_sq z
    rw [← Complex.ofReal_pow, ← this, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [← Complex.exp_sum]
  simp only [evX, map_one, one_mul, gs]
  rw [← Complex.exp_add]
  congr 1
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    Finset.sum_add_distrib, Matrix.trace, Matrix.diag, Matrix.mul_apply, gramX_tr_g, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Pi.star_apply, smul_eq_mul, Pi.smul_apply]
  push_cast
  simp only [hn, Finset.mul_sum, Finset.sum_neg_distrib, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul,
    mul_zero, mul_one, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · conv_lhs => enter [2, y]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
private theorem F0_jG_mul_nG_eq (sg : ℤˣ) (e : ℤ) (b : Matrix (Fin n) (Fin n) ℂ) (hb : bᴴ = b) :
    F0 (pOf sg m) (qOf sg m) e (jG n * nG b) =
      (JJ n).det ^ e * ((-(Complex.I * ((sg : ℤ) : ℂ))) ^ n *
        (1 - (Complex.I * ((sg : ℤ) : ℂ)) • b).det) ^ (-(m : ℤ)) := by
  have hmR : mR (jG n * nG b) = Matrix.fromBlocks 0 1 (-1) (-b) := by
    rw [mR_mul, mR_jG, mR_nG hb]
    simp [JJ, nU, Matrix.fromBlocks_multiply]
  have hD : (mR (jG n * nG b)).det = (JJ n).det := by
    rw [mR_mul, mR_jG, mR_nG hb, Matrix.det_mul]
    simp [nU, Matrix.det_fromBlocks_zero₂₁]
  simp only [F0, f0, u1, u2]
  rw [hD, hmR]
  simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
  rcases Int.units_eq_one_or sg with rfl | rfl
  · simp only [pOf, qOf, if_true]
    have hM : Complex.I • (-1 : Matrix (Fin n) (Fin n) ℂ) + -b =
        (-(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ))) • (1 - (Complex.I * (((1 : ℤˣ) : ℤ) : ℂ)) • b) := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    simp
  · simp only [pOf, qOf]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hne, if_false]
    have hM : -(Complex.I • (-1 : Matrix (Fin n) (Fin n) ℂ)) + -b =
        (-(Complex.I * (((-1 : ℤˣ) : ℤ) : ℂ))) • (1 - (Complex.I * (((-1 : ℤˣ) : ℤ) : ℂ)) • b) := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    simp
end PositivityTheory.SiegelWeilFormula.KLI
end
end

set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (sg : ℤˣ) (e : ℤ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : Matrix (Fin n) (Fin n) ℂ, bᴴ = b →
    F0 (pOf sg m) (qOf sg m) e (jG n * nG b) =
      κ * secN (fun _ : Fin m => true) (2 * Real.pi) (2 * Real.pi * ((sg : ℤ) : ℝ)) (1 : PX m n) b := by
  have hs : ((sg : ℤ) : ℂ) = 1 ∨ ((sg : ℤ) : ℂ) = -1 := by
    rcases Int.units_eq_one_or sg with h | h <;> simp [h]
  have hIs : Complex.I * ((sg : ℤ) : ℂ) ≠ 0 := by
    rcases hs with h | h <;> simp [h, Complex.I_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (((2 * Real.pi : ℝ)) : ℂ) ≠ 0 := by
    push_cast
    exact mul_ne_zero two_ne_zero hpi
  refine ⟨(JJ n).det ^ e * ((-(Complex.I * ((sg : ℤ) : ℂ))) ^ n) ^ (-(m : ℤ)) *
      ((((2 * Real.pi : ℝ)) : ℂ) ^ n / (Real.pi : ℂ) ^ n) ^ m, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ JJ_det_ne)
      (zpow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr hIs))))
      (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hpi)))
  · intro b hb
    have hA : bᵀ.IsHermitian := (show b.IsHermitian from hb).transpose
    have hU : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      hA.eigenvectorUnitary.2
    have hsU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hspec : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * bᵀ *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
      have := hA.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Unitary.conjStarAlgAut_apply, mul_assoc] using this
    have hMd : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun k => -(((2 * Real.pi : ℝ)) : ℂ) +
          Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ) * (hA.eigenvalues k : ℂ)) := by
      have e1 : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          (-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) *
          (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
          -(((2 * Real.pi : ℝ)) : ℂ) • (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) +
          (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) •
            (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * bᵀ *
              (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [e1, hsU, hspec]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hd : ∀ k, 0 < (-(-(((2 * Real.pi : ℝ)) : ℂ) +
        Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ) * (hA.eigenvalues k : ℂ))).re := by
      intro k
      simp [Complex.mul_re]
      exact Real.pi_pos
    have hJ := integral_cexp_quadratic_mul_det_neg_eq_pi_pow _ _ hU _ hd hMd
    have hnegM : -(-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) =
        (((2 * Real.pi : ℝ)) : ℂ) • (1 - (Complex.I * ((sg : ℤ) : ℂ)) • b)ᵀ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [Matrix.one_apply_ne hij]
        ring
    rw [hnegM, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin] at hJ
    have hsec : secN (fun _ : Fin m => true) (2 * Real.pi) (2 * Real.pi * ((sg : ℤ) : ℝ)) (1 : PX m n) b =
        (∫ v : Fin n → ℂ, Complex.exp (star v ⬝ᵥ
          ((-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) *ᵥ v))) ^ m := by
      simp only [secN]
      simp only [evX_one_mul_gs_mul_cexp_eq_prod]
      have hp := integral_fintype_prod_volume_eq_pow (ι := Fin m) (fun v : Fin n → ℂ =>
        Complex.exp (star v ⬝ᵥ ((-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) *ᵥ v)))
      rw [Fintype.card_fin] at hp
      exact hp
    rw [F0_jG_mul_nG_eq sg e b hb, hsec]
    generalize (∫ v : Fin n → ℂ, Complex.exp (star v ⬝ᵥ
          ((-(((2 * Real.pi : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            (Complex.I * (((2 * Real.pi * ((sg : ℤ) : ℝ)) : ℝ) : ℂ)) • bᵀ) *ᵥ v))) = J at hJ ⊢
    generalize (1 - (Complex.I * ((sg : ℤ) : ℂ)) • b).det = Δ at hJ ⊢
    have hΔ : Δ ≠ 0 := by
      rintro rfl
      simp at hJ
      exact pow_ne_zero _ hpi hJ.symm
    have hJ' : J = (Real.pi : ℂ) ^ n / ((((2 * Real.pi : ℝ)) : ℂ) ^ n * Δ) :=
      eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero _ h2) hΔ) hJ
    rw [hJ', mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp
    rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    have hx : Δ * ((((2 * Real.pi : ℝ)) : ℂ) ^ n / (Real.pi : ℂ) ^ n *
        ((Real.pi : ℂ) ^ n / ((((2 * Real.pi : ℝ)) : ℂ) ^ n * Δ))) = 1 := by
      field_simp
    rw [hx, one_pow, mul_one]
end PositivityTheory.SiegelWeilFormula.KLI
