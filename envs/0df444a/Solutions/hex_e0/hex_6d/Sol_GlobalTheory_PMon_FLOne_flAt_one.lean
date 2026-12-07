-- Prove2me | solution 1 for GlobalTheory.PMon.FLOne.flAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:23:57.785059+00:00
-- url     : https://prove2.me/submissions/5cacde1a-9a30-439a-b867-81cf3d129c2a

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriodStatement
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProofStatement
import Definitions.hex_77.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZeroStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOne
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_PMon_FLOne_det_mem
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_PMon_FLOne_mul_mem
import Theorems.hex_9b.hex_5c.Thm_GlobalTheory_PMon_FLOne_one_not_mem
import Theorems.hex_a2.hex_c6.Thm_GlobalTheory_PMon_FLOne_unitM_of
import Theorems.hex_97.hex_5c.Thm_GlobalTheory_PMon_FLOne_det_mem_one
import Theorems.hex_f7.hex_51.Thm_P2M_GlobalTheory_PMon_FLOne_det_mem_one__1b8f98a84de1
import Theorems.hex_0c.hex_95.Thm_GlobalTheory_PMon_FLOne_inv_mul_fixed
import Theorems.hex_93.hex_c1.Thm_GlobalTheory_PMon_FLOne_moore_map
import Theorems.hex_3d.hex_6c.Thm_P2M_GlobalTheory_PMon_FLOne_map_inv__afad47a7bceb
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_PMon_FLOne_tz_inv_mem
import Theorems.hex_1e.hex_93.Thm_P2M_GlobalTheory_PMon_FLOne_kd_alg__d56c74f1d3ce
import Theorems.hex_74.hex_e2.Thm_GlobalTheory_PMon_FLOne_kd_mul_inv
import Theorems.hex_57.hex_8e.Thm_GlobalTheory_PMon_FLOne_isUnit_algebraMap_unramified_mul_period
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_68.hex_51.Thm_Formalism_G_LogP_hX0
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0e.hex_73.Thm_GlobalTheory_PHomCalc_RightAffine_congr
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_PMonE_PrepBd_mul
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_PMon_Fil_mul_right
import Theorems.hex_94.hex_d6.Thm_GlobalTheory_PMon_Fil_sum
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_PMon_MooreDeterminant_det_mem
import Theorems.hex_66.hex_53.Thm_GlobalTheory_PMon_fr_q
import Theorems.hex_ff.hex_dd.Thm_GlobalTheory_PMon_iota_kur
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_PMon_kd_mem_Fil
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_PMon_q_mem_Fil
import Theorems.hex_9a.hex_c4.Thm_GlobalTheory_PMon_tz_add
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_PMon_tz_one
import Theorems.hex_4b.hex_c6.Thm_GlobalTheory_PMon_tz_zero
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_T_bcrisPlus_frobeniusStable_subring_in_filZero
import Theorems.hex_05.hex_50.Thm_GlobalTheory_T_deRhamPeriodRing_field_tPow_filtration_units
import Theorems.hex_dd.hex_a5.Thm_GlobalTheory_T_existsIndependentFrobSolutionsCris_proof
import Theorems.hex_1d.hex_a7.Thm_GlobalTheory_T_exists_secondKind_matrix_moore_det_ne_zero
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_T_mooreDeterminant_crisPlus_ne_zero
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_T_mooreDeterminant_eq_unramified_mul_period
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FLOne
open Matrix
namespace GlobalTheory.PMon.FLOne
theorem _root_.solution : FLAt 1 := by
  intro l _ P AI T n _ _ U x y hxy hU hc
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain rfl : x1 = 0 := Subsingleton.elim _ _
  obtain rfl : y1 = 0 := Subsingleton.elim _ _
  have h2 : x2 ≠ y2 := fun e => hxy (by rw [e])
  set h := Fintype.card n with hhdef
  have hh : 2 ≤ h := Fintype.one_lt_card_iff.2 ⟨x2, y2, h2⟩
  let e : n ≃ Fin h := Fintype.equivFin n
  set U0 : Matrix n n P.R.BdR := (U 0 : Matrix n n P.R.BdR) with hU0
  have hI := GlobalTheory.T.deRhamPeriodRing_field_tPow_filtration_units l P AI T

  let lam : Fin h → P.R.BdR := fun k => U0 (e.symm k) x2
  have hlam0 : ∀ k, lam k ∈ Fil P 0 := fun k => (hU 0).1 _ _
  have hind : ∀ c : Fin h → ℚ_[l], ∑ j, c j • lam j ∈ Fil P 1 → c = 0 := by
    intro c hcs
    have hc' := hc (fun i => algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (c (e i))) (fun i => fr_q 1 _) (by
      have : ∑ i, kd P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (c (e i))) * (U (0 : Fin 1) : Matrix n n P.R.BdR) i x2 =
          ∑ j, c j • lam j := by
        refine Fintype.sum_equiv e _ _ fun i => ?_
        simp [lam, kd_alg', Algebra.smul_def, hU0]
      rw [this]; exact hcs)
    funext k
    have := congrFun hc' (e.symm k)
    simpa using this
  have hunit : ∃ k, lam k ∉ Fil P 1 := by
    by_contra hne
    push_neg at hne
    have := hind (Pi.single ⟨0, by omega⟩ 1) (Fil_sum fun j _ => by
      rw [Algebra.smul_def]; exact Fil_mul_left (q_mem_Fil P _) (hne j))
    simpa using congrFun this ⟨0, by omega⟩
  obtain ⟨a, ha_phi, ha_fil, ha_sum, ha_det⟩ := GlobalTheory.T.exists_secondKind_matrix_moore_det_ne_zero l P AI T h hh lam hlam0 hind
  have hdetι : P.ιB (Matrix.of fun i j : Fin h => P.φB^[i] (a j)).det ∈ Fil P 1 := by
    obtain ⟨k, hk⟩ := hunit
    change (P.ιB : P.R.B →+* P.R.BdR) _ ∈ _
    rw [RingHom.map_det]
    refine det_mem_one T _ lam (fun i j => ha_fil i j) hlam0 k hk fun i => ?_
    have := ha_sum i
    simp only [mulVec, dotProduct]
    convert this using 2 with j
    rw [mul_comm]; rfl
  obtain ⟨κ, hκ, hdetA⟩ := GlobalTheory.T.mooreDeterminant_eq_unramified_mul_period l P AI T h (by omega) a ha_phi ha_fil ha_det hdetι

  set Ma : Matrix (Fin h) (Fin h) P.R.B := Matrix.of fun i j : Fin h => P.φB^[i] (a j) with hMa
  set A : Matrix n n P.R.B := Ma.submatrix e e with hA
  have hAdet : A.det = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B κ * P.tB := by rw [hA, Matrix.det_submatrix_equiv_self, hdetA]
  have hAu : IsUnit A.det := by rw [hAdet]; exact isUnit_algebraMap_unramified_mul_period hκ
  set Dx : Matrix n n P.R.BdR := diagonal fun j => if j = x2 then tz P (-1) else 1 with hDx
  set Um : Matrix n n P.R.BdR := A.map P.ιB * U0 * Dx with hUm
  have hAU0 : ∀ i j, (A.map P.ιB * U0) i j ∈ Fil P 0 := mul_mem _ _ (fun i j => ha_fil _ _) (hU 0).1
  have hAU1 : ∀ i, (A.map P.ιB * U0) i x2 ∈ Fil P 1 := by
    intro i
    have := ha_sum (e i)
    rw [Matrix.mul_apply]
    convert this using 1
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp [lam, hA, hMa, ev, mul_comm]
  have hUm0 : ∀ i j, Um i j ∈ Fil P 0 := by
    intro i j
    rw [hUm, Matrix.mul_diagonal]
    by_cases hj : j = x2
    · subst hj; rw [if_pos rfl, mul_comm]; exact tz_inv_mem T (hAU1 i)
    · rw [if_neg hj, mul_one]; exact hAU0 i j
  have hUmdet : Um.det = kd P κ * U0.det := by
    have hdι : (A.map P.ιB).det = P.ιB A.det := ((P.ιB : P.R.B →+* P.R.BdR).map_det A).symm
    have hDxd : Dx.det = tz P (-1) := by
      rw [hDx, det_diagonal, Finset.prod_ite_eq']; simp
    have ht : tz P 1 * tz P (-1) = 1 := by rw [← tz_add]; simp [tz_zero]
    rw [hUm, det_mul, det_mul, hdι, hDxd, hAdet, map_mul, iota_kur, ← tz_one]
    linear_combination (kd P κ * U0.det) * ht
  have hU0inv : U0 * ((U 0)⁻¹ : GL n P.R.BdR) = 1 := by rw [hU0, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨U', hU'eq, hU'u⟩ := unitM_of Um hUm0 (kd P κ⁻¹ * Matrix.det (((U 0)⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR))
    (Fil_mul_left (kd_mem_Fil P _) (det_mem _ (hU 0).2)) (by
      rw [hUmdet]
      have h1 := kd_mul_inv (P := P) hκ
      have h2 : U0.det * (((U 0)⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR).det = 1 := by rw [← det_mul, hU0inv, det_one]
      linear_combination (U0.det * (((U 0)⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR).det) * h1 + h2)

  set V : Matrix n n P.R.BdR := ((U'⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR) with hV
  have hVU : V * Um = 1 := by rw [hV, ← hU'eq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let μ : Fin h → P.R.BdR := fun k => V y2 (e.symm k)
  have hμ0 : ∀ k, μ k ∈ Fil P 0 := fun k => hU'u.2 _ _
  have hμu : ∃ k, μ k ∉ Fil P 1 := by
    by_contra hne
    push_neg at hne
    have h1 : (V * Um) y2 y2 ∈ Fil P 1 := by
      rw [Matrix.mul_apply]
      exact Fil_sum fun j _ => Fil_mul_right (by simpa [μ] using hne (e j)) (hUm0 j y2)
    rw [hVU, Matrix.one_apply_eq] at h1
    exact one_not_mem h1
  obtain ⟨b, hb_plus, hb_phi, hb_ind, hb_sum⟩ := GlobalTheory.T.existsIndependentFrobSolutionsCris_proof l P AI T h hh μ hμ0 hμu
  have hb_det := GlobalTheory.T.mooreDeterminant_crisPlus_ne_zero l P AI T h h le_rfl b hb_plus hb_phi hb_ind
  have hb_fil : ∀ (i : ℕ) j, ev P i (b j) ∈ Fil P 0 := fun i j => (GlobalTheory.T.bcrisPlus_frobeniusStable_subring_in_filZero l P AI T).2.1 _ (hb_plus j) i
  have hdetιb : P.ιB (Matrix.of fun i j : Fin h => P.φB^[i] (b j)).det ∈ Fil P 1 := by
    obtain ⟨k, hk⟩ := hμu
    change (P.ιB : P.R.B →+* P.R.BdR) _ ∈ _
    rw [RingHom.map_det]
    refine det_mem_one' T _ μ (fun i j => hb_fil i j) hμ0 k hk fun j => ?_
    change ∑ i, μ i * ev P i (b j) ∈ Fil P 1
    exact hb_sum j
  obtain ⟨κ', hκ', hdetB⟩ := GlobalTheory.T.mooreDeterminant_eq_unramified_mul_period l P AI T h (by omega) b hb_phi hb_fil hb_det hdetιb

  set Mb : Matrix (Fin h) (Fin h) P.R.B := Matrix.of fun i j : Fin h => P.φB^[i] (b j) with hMb
  set Bm : Matrix n n P.R.B := Mb.submatrix e e with hBm
  have hBdet : Bm.det = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B κ' * P.tB := by rw [hBm, Matrix.det_submatrix_equiv_self, hdetB]
  have hBu : IsUnit Bm.det := by rw [hBdet]; exact isUnit_algebraMap_unramified_mul_period hκ'
  set Dy : Matrix n n P.R.BdR := diagonal fun j => if j = y2 then tz P (-1) else 1 with hDy
  set X : Matrix n n P.R.BdR := V * Bm.map P.ιB with hX
  have hX0 : ∀ i j, X i j ∈ Fil P 0 := mul_mem _ _ hU'u.2 (fun i j => hb_fil _ _)
  have hX1 : ∀ j, X y2 j ∈ Fil P 1 := by
    intro j
    have := hb_sum (e j)
    rw [hX, Matrix.mul_apply]
    convert this using 1
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp [μ, hBm, hMb, ev]
  set Wm : Matrix n n P.R.BdR := Dy * X with hWm
  have hWm0 : ∀ i j, Wm i j ∈ Fil P 0 := by
    intro i j
    rw [hWm, Matrix.diagonal_mul]
    by_cases hi : i = y2
    · subst hi; rw [if_pos rfl]; exact tz_inv_mem T (hX1 j)
    · rw [if_neg hi, one_mul]; exact hX0 i j
  have hVUm : V.det * Um.det = 1 := by rw [← det_mul, hVU, det_one]
  have ht : tz P (-1) * tz P 1 = 1 := by rw [← tz_add]; simp [tz_zero]
  have hWmdet : Wm.det = kd P κ' * V.det := by
    have hdι : (Bm.map P.ιB).det = P.ιB Bm.det := ((P.ιB : P.R.B →+* P.R.BdR).map_det Bm).symm
    have hDyd : Dy.det = tz P (-1) := by
      rw [hDy, det_diagonal, Finset.prod_ite_eq']; simp
    rw [hWm, hX, det_mul, det_mul, hdι, hDyd, hBdet, map_mul, iota_kur, ← tz_one]
    linear_combination (kd P κ' * V.det) * ht
  obtain ⟨W, hWeq, hWu⟩ := unitM_of Wm hWm0 (kd P κ'⁻¹ * Um.det)
    (Fil_mul_left (kd_mem_Fil P _) (det_mem _ hUm0)) (by
      rw [hWmdet]
      have h1 := kd_mul_inv (P := P) hκ'
      linear_combination (V.det * Um.det) * h1 + hVUm)

  have hRu : IsUnit (A⁻¹ * Bm).det := by rw [det_mul]; exact (isUnit_nonsing_inv_det A hAu).mul hBu
  refine ⟨Matrix.nonsingInvUnit (A⁻¹ * Bm) hRu, fun i j => ?_, fun m => ?_⟩
  · set C : Matrix n n P.R.B := (comp P.R.B (l : P.R.B) h).submatrix e e
    have hMa' := moore_map (P.φB : P.R.B →+* P.R.B) (l : P.R.B) h a ha_phi
    have hMb' := moore_map (P.φB : P.R.B →+* P.R.B) (l : P.R.B) h b hb_phi
    have hA' : A.map (P.φB : P.R.B →+* P.R.B) = C * A := by
      rw [hA, ← Matrix.submatrix_map]
      exact (congrArg (fun M => Matrix.submatrix M e e) hMa').trans (Matrix.submatrix_mul_equiv _ _ _ e _).symm
    have hB' : Bm.map (P.φB : P.R.B →+* P.R.B) = C * Bm := by
      rw [hBm, ← Matrix.submatrix_map]
      exact (congrArg (fun M => Matrix.submatrix M e e) hMb').trans (Matrix.submatrix_mul_equiv _ _ _ e _).symm
    have := congrFun (congrFun (inv_mul_fixed (P.φB : P.R.B →+* P.R.B) A Bm C hAu hA' hB') i) j
    exact this
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    refine ⟨W, hWu, ?_⟩
    have hev : ev P ((0 : Fin 1) : ℕ) = P.ιB := funext fun _ => rfl
    have hιAu : IsUnit (A.map P.ιB).det := by
      have h := hAu.map (P.ιB : P.R.B →+* P.R.BdR)
      rw [RingHom.map_det] at h
      exact h
    have hDε : diagonal (fun j => tz P (eps ((0 : Fin 1), x2) ((0 : Fin 1), y2) ((0 : Fin 1), j))) * Dy = Dx := by
      rw [hDy, hDx, diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases hjx : j = x2
      · subst hjx; simp [eps, h2]
      · by_cases hjy : j = y2
        · subst hjy; simp [eps, hjx, Ne.symm hjx]; rw [mul_comm]; exact ht
        · simp [eps, hjx, hjy, tz_zero]
    have hUmV : Um * V = 1 := mul_eq_one_comm.1 hVU
    change (A⁻¹ * Bm).map (ev P ((0 : Fin 1) : ℕ)) = U0 * _ * (W : Matrix n n P.R.BdR)
    have hinv : (A⁻¹).map P.ιB = (A.map P.ιB)⁻¹ := map_inv' (P.ιB : P.R.B →+* P.R.BdR) A hAu
    rw [hev, hWeq, Matrix.map_mul, hinv]
    calc (A.map P.ιB)⁻¹ * Bm.map P.ιB = (A.map P.ιB)⁻¹ * (Um * V) * Bm.map P.ιB := by
          rw [hUmV, Matrix.mul_one]
      _ = U0 * Dx * V * Bm.map P.ιB := by
          rw [hUm, Matrix.mul_assoc (A.map P.ιB), Matrix.mul_assoc (A.map P.ιB), ← Matrix.mul_assoc (A.map P.ιB)⁻¹,
            Matrix.nonsing_inv_mul _ hιAu, Matrix.one_mul]
      _ = _ := by
          rw [hWm, hX, ← hDε]
          simp only [Matrix.mul_assoc]
end GlobalTheory.PMon.FLOne
