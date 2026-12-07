-- Prove2me | solution 1 for GlobalTheory.BKLim.exists_beta_of_disc_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:02.250635+00:00
-- url     : https://prove2.me/submissions/66483473-fe1d-45aa-aeb6-727f0cece72e

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumns
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPow
import Definitions.hex_52.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongrPowE
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBetaOfDiscCocycle
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_BKLim_BetaDR_map_mk_eq_iff
import Theorems.hex_eb.hex_25.Thm_GlobalTheory_BKLim_BetaDR_map_smul_mat
import Theorems.hex_6a.hex_f6.Thm_GlobalTheory_BKLim_BetaDR_map_sub_mat
import Theorems.hex_71.hex_a2.Thm_GlobalTheory_BKLim_BetaDR_map_mul_three
import Theorems.hex_98.hex_cf.Thm_GlobalTheory_BKLim_BetaDR_map_entry_sub_smul_one
import Theorems.hex_a6.hex_ea.Thm_GlobalTheory_BKLim_BetaDR_mat_approx
import Theorems.hex_24.hex_1c.Thm_GlobalTheory_BKLim_BetaDR_mat_lift
import Theorems.hex_96.hex_33.Thm_GlobalTheory_BKLim_BetaDR_dvd_gal_E
import Theorems.hex_ff.hex_2b.Thm_GlobalTheory_BKLim_BetaDR_dvd_of_iS_dvd
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_5a.hex_4c.Thm_GlobalTheory_BSP_ainf_dvd_of_disc_dvd
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_BSP_exists_discMaps
import Theorems.hex_e8.hex_ac.Thm_GlobalTheory_BSP_isUnit_toDisc_frobS_E
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.BKLim.BetaDR
namespace GlobalTheory.BKLim
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d N : ℕ) (κ : ↥(GK K) → Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀)) (φε : ↥(GK K) → Matrix (Fin d) (Fin d) (Ainf l)) (H : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀)) (i : bk.DS bk.ρ₀ →+* bk.DA bk.ρ₀), IsDiscMap bk.ev i → IsUnit H → (∀ m : ℕ, ∃ (k : ℕ) (Λ : Matrix (Fin d) (Fin d) bk.S), (∀ a b, bk.E ∣ (Λ - (l : bk.S) ^ k • (1 : Matrix (Fin d) (Fin d) bk.S)) a b) ∧ ∀ (g : ↥(GK K)) (G : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀), IsDiscMap (Per.σA (g : GQ l)) G → ∀ a b, bk.iS bk.E ^ m ∣ (κ g * (Λ.map bk.iS).map G - Λ.map bk.iS) a b) → (∀ (g : ↥(GK K)) (G : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀), IsDiscMap (Per.σA (g : GQ l)) G → G (bk.iS (frobS l bk.a bk.E)) ^ N • (H.map i * (φε g).map bk.iA) = bk.iS (frobS l bk.a bk.E) ^ N • (κ g * (H.map i).map G)) → ∀ m : ℕ, ∃ (k : ℕ) (β : Matrix (Fin d) (Fin d) bk.S), (∀ a b, bk.E ∣ (β - (l : bk.S) ^ k • (1 : Matrix (Fin d) (Fin d) bk.S)) a b) ∧ ∀ (g : ↥(GK K)) a b, bk.ev bk.E ^ m ∣ (φε g * (β.map bk.ev).map (Per.σA (g : GQ l)) - β.map bk.ev) a b := by
  intro l _ K bk d N κ φε H i hi hH hΛ hmain m₀
  obtain ⟨hmap, hgal, -, hρ0, -, -⟩ := GlobalTheory.BSP.exists_discMaps l K bk
  set m := m₀ + 1 with hm

  obtain ⟨u, hu⟩ := isUnit_toDisc_frobS_E l K bk
  obtain ⟨U, hU⟩ := hH
  set v : bk.DS bk.ρ₀ := ((u⁻¹ : (bk.DS bk.ρ₀)ˣ) : bk.DS bk.ρ₀) with hv
  set H₁ : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀) := v ^ N • H with hH₁
  set H₁' : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀) := (u : bk.DS bk.ρ₀) ^ N • ((U⁻¹ : (Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀))ˣ) : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀)) with hH₁'
  have hvu : v * (u : bk.DS bk.ρ₀) = 1 := Units.inv_mul u
  have hH11 : H₁ * H₁' = 1 := by
    rw [hH₁, hH₁', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, hvu, one_pow, one_smul, ← hU, Units.mul_inv]
  have hH12 : H₁' * H₁ = 1 := by
    rw [hH₁, hH₁', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, mul_comm, hvu, one_pow, one_smul, ← hU,
      Units.inv_mul]

  have hmapt : ∀ P : Matrix (Fin d) (Fin d) bk.S, (P.map (toDisc l (X : bk.S) bk.ρ₀)).map i = P.map bk.iS := by
    intro P; ext a b; exact hi.ext _
  set A := H₁.map i with hA
  set A' := H₁'.map i with hA'
  have hAA' : A * A' = 1 := by rw [hA, hA', ← Matrix.map_mul, hH11, Matrix.map_one _ (map_zero i) (map_one i)]
  have hA'A : A' * A = 1 := by rw [hA, hA', ← Matrix.map_mul, hH12, Matrix.map_one _ (map_zero i) (map_one i)]
  have hiv : i v * bk.iS (frobS l bk.a bk.E) = 1 := by
    have e : bk.iS (frobS l bk.a bk.E) = i (toDisc l (X : bk.S) bk.ρ₀ (frobS l bk.a bk.E)) := (hi.ext _).symm
    rw [e, ← hu, ← map_mul, hvu, map_one]
  have key : ∀ (g : ↥(GK K)) (G : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀), IsDiscMap (Per.σA (g : GQ l)) G →
      A * (φε g).map bk.iA = κ g * A.map G := by
    intro g G hG
    have hGiv : G (i v) * G (bk.iS (frobS l bk.a bk.E)) = 1 := by rw [← map_mul, hiv, map_one]
    have e1 : A = i v ^ N • H.map i := by rw [hA, hH₁, map_smul_mat, map_pow]
    have e2 : A.map G = G (i v) ^ N • (H.map i).map G := by rw [e1, map_smul_mat, map_pow]
    calc A * (φε g).map bk.iA = i v ^ N • (H.map i * (φε g).map bk.iA) := by rw [e1, Matrix.smul_mul]
      _ = (i v ^ N * G (i v) ^ N) • (G (bk.iS (frobS l bk.a bk.E)) ^ N • (H.map i * (φε g).map bk.iA)) := by
          rw [smul_smul, mul_assoc, ← mul_pow, hGiv, one_pow, mul_one]
      _ = (i v ^ N * G (i v) ^ N) • (bk.iS (frobS l bk.a bk.E) ^ N • (κ g * (H.map i).map G)) := by
          rw [hmain g G hG]
      _ = G (i v) ^ N • (κ g * (H.map i).map G) := by
          rw [smul_smul, mul_comm (i v ^ N), mul_assoc, ← mul_pow, hiv, one_pow, mul_one]
      _ = κ g * A.map G := by rw [e2, Matrix.mul_smul]
  obtain ⟨k₁, Λ, hΛE, hΛinv⟩ := hΛ m
  obtain ⟨k₂, Hs, hHsE, hHsinv⟩ := mat_lift bk m H₁
  obtain ⟨k₃, β, hβ⟩ := mat_approx bk m (H₁' * Λ.map (toDisc l (X : bk.S) bk.ρ₀) * Hs.map (toDisc l (X : bk.S) bk.ρ₀))
  have hM : (H₁' * Λ.map (toDisc l (X : bk.S) bk.ρ₀) * Hs.map (toDisc l (X : bk.S) bk.ρ₀)).map i =
      A' * Λ.map bk.iS * Hs.map bk.iS := by
    rw [Matrix.map_mul, Matrix.map_mul, hmapt, hmapt]
  set L := Λ.map bk.iS with hL
  set Hm := Hs.map bk.iS with hHm
  set B := β.map bk.iS with hB
  have hβD : ∀ a b, bk.iS bk.E ^ m ∣ ((l : bk.DA bk.ρ₀) ^ k₃ • (A' * L * Hm)) a b - B a b := by
    intro a b
    have h := map_dvd i (hβ a b)
    rw [map_pow, hi.ext, map_sub, map_mul, map_pow, map_natCast, hi.ext] at h
    rw [← hM]
    exact h
  refine ⟨k₁ + k₂ + k₃, β, fun a b => ?_, fun g a b => ?_⟩
  · apply dvd_of_iS_dvd bk
    rw [map_entry_sub_smul_one]
    set q := Ideal.Quotient.mk (Ideal.span {bk.iS bk.E}) with hq
    have hE1 : bk.iS bk.E ∣ bk.iS bk.E ^ m := dvd_pow_self _ (by omega)
    have eL : L.map q = (q (l : bk.DA bk.ρ₀) ^ k₁) • 1 := by
      have h : L.map q = ((bk.iS ((l : bk.S) ^ k₁)) • (1 : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀))).map q :=
        (map_mk_eq_iff _ _ _).2 fun a b => by rw [← map_entry_sub_smul_one]; exact map_dvd bk.iS (hΛE a b)
      rw [h, map_smul_mat, Matrix.map_one _ (map_zero q) (map_one q)]
      simp only [map_pow, map_natCast]
    have eH : Hm.map q = (q (l : bk.DA bk.ρ₀) ^ k₂) • A.map q := by
      have h : Hm.map q = ((l : bk.DA bk.ρ₀) ^ k₂ • A).map q :=
        (map_mk_eq_iff _ _ _).2 fun a b => by
          have h1 := map_dvd i (hHsE a b)
          rw [hi.ext, map_sub, map_mul, map_pow, map_natCast, hi.ext] at h1
          exact h1
      rw [h, map_smul_mat, map_pow]
    have eB : B.map q = ((l : bk.DA bk.ρ₀) ^ k₃ • (A' * L * Hm)).map q :=
      ((map_mk_eq_iff _ _ _).2 fun a b => dvd_trans hE1 (hβD a b)).symm
    have hq0 : (bk.iS ((l : bk.S) ^ (k₁ + k₂ + k₃)) • (1 : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀))).map q = B.map q := by
      rw [eB, map_smul_mat q, map_smul_mat q, map_mul_three, eL, eH, Matrix.map_one _ (map_zero q) (map_one q)]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      rw [← Matrix.map_mul, hA'A, Matrix.map_one _ (map_zero q) (map_one q)]
      congr 1
      simp only [map_pow, map_natCast]
      ring
    exact (map_mk_eq_iff _ _ _).1 hq0.symm a b
  · obtain ⟨G, hG⟩ := hgal bk.ρ₀ hρ0 (g : GQ l)
    set q := Ideal.Quotient.mk (Ideal.span {bk.iS bk.E ^ m}) with hq
    have hGE : bk.iS bk.E ∣ G (bk.iS bk.E) := by
      obtain ⟨w, hw⟩ := dvd_gal_E bk (g : GQ l)
      show bk.iS bk.E ∣ G (toDisc l (bk.ev X) bk.ρ₀ (bk.ev bk.E))
      rw [hG.ext, hw, map_mul]
      exact dvd_mul_right _ _
    have hGd : ∀ x, bk.iS bk.E ^ m ∣ x → bk.iS bk.E ^ m ∣ G x := by
      rintro x ⟨y, rfl⟩
      rw [map_mul, map_pow]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hGE m) _
    have hGm : ∀ P P' : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀), (∀ a b, bk.iS bk.E ^ m ∣ P a b - P' a b) →
        ∀ a b, bk.iS bk.E ^ m ∣ (P.map G) a b - (P'.map G) a b := by
      intro P P' h a b
      simp only [Matrix.map_apply]
      rw [← map_sub]
      exact hGd _ (h a b)
    have hφA : (φε g).map bk.iA * A'.map G = A' * κ g := by
      have hAG : A.map G * A'.map G = 1 := by
        rw [← Matrix.map_mul, hAA', Matrix.map_one _ (map_zero G) (map_one G)]
      calc (φε g).map bk.iA * A'.map G = A' * (A * (φε g).map bk.iA) * A'.map G := by
            rw [← Matrix.mul_assoc A', hA'A, Matrix.one_mul]
        _ = A' * κ g * (A.map G * A'.map G) := by rw [key g G hG]; simp only [Matrix.mul_assoc]
        _ = A' * κ g := by rw [hAG, Matrix.mul_one]
    have eΛ : (κ g * L.map G).map q = L.map q := (map_mk_eq_iff _ _ _).2 (hΛinv g G hG)
    have eH : (Hm.map G).map q = Hm.map q := (map_mk_eq_iff _ _ _).2 fun a b => by
      have h := map_dvd bk.iA (hHsinv g a b)
      rw [map_pow, map_sub] at h
      have e : G (bk.iS (Hs a b)) = bk.iA (Per.σA (g : GQ l) (bk.ev (Hs a b))) := hG.ext _
      show bk.iS bk.E ^ m ∣ G (bk.iS (Hs a b)) - bk.iS (Hs a b)
      rw [e]
      exact h
    have eB : B.map q = ((l : bk.DA bk.ρ₀) ^ k₃ • (A' * L * Hm)).map q := ((map_mk_eq_iff _ _ _).2 hβD).symm
    have eBG : (B.map G).map q = (((l : bk.DA bk.ρ₀) ^ k₃ • (A' * L * Hm)).map G).map q :=
      ((map_mk_eq_iff _ _ _).2 (hGm _ _ hβD)).symm
    have hid : (φε g).map bk.iA * ((l : bk.DA bk.ρ₀) ^ k₃ • (A' * L * Hm)).map G =
        (l : bk.DA bk.ρ₀) ^ k₃ • (A' * (κ g * L.map G) * Hm.map G) := by
      rw [map_smul_mat, map_pow, map_natCast, map_mul_three, Matrix.mul_smul]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hφA]
      simp only [Matrix.mul_assoc]
    have hfin : ((φε g).map bk.iA * B.map G).map q = B.map q := by
      rw [Matrix.map_mul, eBG, ← Matrix.map_mul, hid, eB, map_smul_mat q _ (A' * (κ g * L.map G) * Hm.map G),
        map_smul_mat q _ (A' * L * Hm), map_mul_three q A' (κ g * L.map G) (Hm.map G), eΛ, eH, map_mul_three q A' L Hm]
    have hdiv := (map_mk_eq_iff _ _ _).1 hfin a b
    have hσ : ((β.map bk.ev).map (Per.σA (g : GQ l))).map bk.iA = B.map G := by
      ext a b
      exact (hG.ext _).symm
    have hmat : (φε g * (β.map bk.ev).map (Per.σA (g : GQ l)) - β.map bk.ev).map bk.iA =
        (φε g).map bk.iA * B.map G - B := by
      rw [map_sub_mat, Matrix.map_mul, hσ]
      rfl
    have h2 : bk.iS bk.E ^ m ∣ bk.iA ((φε g * (β.map bk.ev).map (Per.σA (g : GQ l)) - β.map bk.ev) a b) := by
      have h := congrFun (congrFun hmat a) b
      rw [Matrix.map_apply] at h
      rw [h]
      exact hdiv
    have h3 := (GlobalTheory.BSP.ainf_dvd_of_disc_dvd l K bk _).1 m h2
    exact dvd_trans (pow_dvd_pow _ (by omega)) h3
end GlobalTheory.BKLim
