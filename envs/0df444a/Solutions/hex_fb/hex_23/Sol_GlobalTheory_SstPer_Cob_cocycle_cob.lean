-- Prove2me | solution 1 for GlobalTheory.SstPer.Cob.cocycle_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:55.692668+00:00
-- url     : https://prove2.me/submissions/b61691c8-30e2-4348-805c-8af0899be935

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
import Theorems.hex_23.hex_75.Thm_GlobalTheory_SstPer_Cob_texp_cocycle
import Theorems.hex_61.hex_7f.Thm_GlobalTheory_SstPer_Cob_map_sum_smul_pow
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_SstPer_Cob_map_smul_matrix
import Theorems.hex_0d.hex_f0.Thm_GlobalTheory_SstPer_Cob_aDp_zA_ecoef
import Theorems.hex_13.hex_81.Thm_P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_56.hex_a9.Thm_GlobalTheory_SstPer_ecoefQ_norm_le
import Theorems.hex_cf.hex_f5.Thm_GlobalTheory_SstPer_ecoef_val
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
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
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
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SstPer GlobalTheory.SstPer.Cob
namespace GlobalTheory.SstPer.Cob
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (C : Core l), Fits T C → ∀ (d k k₀ : ℕ) (Mn : Matrix (Fin d) (Fin d) (Wq l bk.a)) (c : ↥(GK K) → ℤ_[l]), (∀ i < d, ‖GlobalTheory.SstPer.ecoefQ l k₀ k i‖ ≤ 1) → Mn ^ d = 0 → (∀ m : ℕ, ∃ (k : ℕ) (s : bk.S), bk.E ∣ s ∧ ∀ g : ↥(GK K), aDp l (Per.σA (g : GQ l) (bk.ev s) - bk.ev s) - (l : Per.BdRp l) ^ k * (aDp l (Per.zA l (c g)) * C.j C.t) ∈ Per.FilP l m) → ∀ m : ℕ, ∃ (kk : ℕ) (Λ : Matrix (Fin d) (Fin d) (bk.S)), (∀ i j, bk.E ∣ (Λ - (l : bk.S) ^ kk • (1 : Matrix (Fin d) (Fin d) (bk.S))) i j) ∧ ∀ (g : ↥(GK K)) i j, C.j ((GlobalTheory.SstPer.kap C bk k₀ k Mn (c g) * (Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)).map (sigA (g : GQ l)) - (l : Per.Acris l) ^ k₀ • Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)) i j) ∈ Per.FilP l m := by
  intro l _ K bk P AI T C _ d k k₀ Mn c hk hMn hlog m
  obtain ⟨k', s, hEs, hs⟩ := hlog m
  obtain ⟨e, m', hm', hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero d) l
    (Fact.out : l.Prime).ne_one
  have hnorm : ∀ n < d, ‖ecoefQ l (e + (k' + k) * d) (k' + k) n‖ ≤ 1 :=
    fun n hn => ecoefQ_norm_le (k' + k) hm' hd hn
  let cf : ℕ → bk.S := fun n =>
    PowerSeries.C (algebraMap ℤ_[l] (Wq l bk.a) ((-1) ^ n * ecoef l (e + (k' + k) * d) (k' + k) n))
  let Λ : Matrix (Fin d) (Fin d) bk.S :=
    ∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n
  refine ⟨e + (k' + k) * d, Λ, ?_, ?_⟩
  · intro i j
    rcases d with _ | d
    · exact i.elim0
    have h0 : ecoef l (e + (k' + k) * (d + 1)) (k' + k) 0 = (l : ℤ_[l]) ^ (e + (k' + k) * (d + 1)) := by
      apply Subtype.ext
      rw [ecoef_val (hnorm 0 d.succ_pos)]
      simp [ecoefQ]
    have hc0 : cf 0 = (l : bk.S) ^ (e + (k' + k) * (d + 1)) := by
      simp only [cf, pow_zero, one_mul, h0, map_pow, map_natCast]
    have hΛ : Λ - (l : bk.S) ^ (e + (k' + k) * (d + 1)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) bk.S) =
        ∑ n ∈ Finset.range d, (cf (n + 1) * s ^ (n + 1)) • (Mn.map PowerSeries.C) ^ (n + 1) := by
      simp only [Λ]
      rw [Finset.sum_range_succ', hc0, pow_zero, pow_zero, mul_one, add_sub_cancel_right]
    rw [hΛ, Matrix.sum_apply]
    refine Finset.dvd_sum fun n _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hEs.trans (dvd_pow_self s n.succ_ne_zero)) _) _
  · intro g i j
    let I := Per.FilP l m
    let Θ : Per.Acris l →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp C.j
    let ψ : ℚ →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp (qD C)
    let lam : Per.BdRp l ⧸ I := ψ ((l : ℚ)⁻¹)
    let φ : bk.S →+* Per.Acris l := (algebraMap (Ainf l) (Per.Acris l)).comp bk.ev
    let H0 : bk.S →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp ((aDp l).comp bk.ev)
    let H1 : bk.S →+* Per.BdRp l ⧸ I :=
      (Ideal.Quotient.mk I).comp ((aDp l).comp ((Per.σA (g : GQ l)).comp bk.ev))
    let N : Matrix (Fin d) (Fin d) (Per.BdRp l ⧸ I) := (Mn.map PowerSeries.C).map H0
    let z : Per.BdRp l ⧸ I := Ideal.Quotient.mk I (aDp l (Per.zA l (c g)) * C.j C.t)
    let Y : Per.BdRp l ⧸ I := Ideal.Quotient.mk I (aDp l (bk.ev s))
    have hj : ∀ x : Ainf l, C.j (algebraMap (Ainf l) (Per.Acris l) x) = aDp l x :=
      fun x => by
        have h := C.j_cris.on0 (algebraMap (Per.Ainf l) (Per.Acris0 l) x)
        rw [← GlobalTheory.RingIface.tower, Subalgebra.coe_algebraMap] at h
        exact h
    have hσ : ∀ x : Ainf l, sigA (g : GQ l) (algebraMap (Ainf l) (Per.Acris l) x) =
        algebraMap (Ainf l) (Per.Acris l) (Per.σA (g : GQ l) x) :=
      fun x => (GlobalTheory.CrisMaps.sigA_extends (g : GQ l)).alg x
    have hC0 : ∀ w, H0 (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w)) := fun w => by
      simp only [H0, RingHom.comp_apply, bk.ev_C]
    have hC1 : ∀ w, H1 (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w)) := fun w => by
      simp only [H1, RingHom.comp_apply, bk.ev_C, bk.gal_w]
    have m0 : (Λ.map φ).map Θ = Λ.map H0 := by
      ext a b
      simp only [Matrix.map_apply, Θ, φ, H0, RingHom.comp_apply, hj]
    have m1 : ((Λ.map φ).map (sigA (g : GQ l))).map Θ = Λ.map H1 := by
      ext a b
      simp only [Matrix.map_apply, Θ, φ, H1, RingHom.comp_apply, hσ, hj]
    have hN : N ^ d = 0 := by
      simp only [N, ← RingHom.mapMatrix_apply, ← map_pow, hMn, map_zero]
    have hN1 : (Mn.map PowerSeries.C).map H1 = N := by
      ext a b
      simp only [N, Matrix.map_apply, hC0, hC1]
    have hNk : (Mn.map (((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev).comp PowerSeries.C)).map Θ = N := by
      ext a b
      simp only [N, Matrix.map_apply, hC0, Θ, RingHom.comp_apply, hj, bk.ev_C]
    have hY : H1 s = Y + (l : Per.BdRp l ⧸ I) ^ k' * z := by
      have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 (hs g)
      simp only [map_sub, map_mul, map_pow, map_natCast] at h
      simp only [H1, Y, z, RingHom.comp_apply, map_mul]
      linear_combination h
    have e0 : (Λ.map φ).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ (e + (k' + k) * d) * ψ ((n.factorial : ℚ)⁻¹) *
          (-(lam ^ (k' + k)) * Y) ^ n) • N ^ n := by
      rw [m0]
      show (∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n).map H0 = _
      rw [map_sum_smul_pow H0 cf s]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [show H0 (cf n) = _ from coef_Λ C bk H0 hC0 (hnorm n (Finset.mem_range.1 hn))]
      simp only [ψ, lam, RingHom.comp_apply]
      congr 1
      simp only [H0, Y, RingHom.comp_apply]
      ring
    have e1 : ((Λ.map φ).map (sigA (g : GQ l))).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ (e + (k' + k) * d) * ψ ((n.factorial : ℚ)⁻¹) *
          (-(lam ^ (k' + k)) * (Y + (l : Per.BdRp l ⧸ I) ^ k' * z)) ^ n) • N ^ n := by
      rw [m1]
      show (∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n).map H1 = _
      rw [map_sum_smul_pow H1 cf s, hN1, hY]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [show H1 (cf n) = _ from coef_Λ C bk H1 hC1 (hnorm n (Finset.mem_range.1 hn))]
      simp only [ψ, lam, RingHom.comp_apply]
      congr 1
      rw [mul_pow (-_) (Y + _)]
      ring
    have eK : (kap C bk k₀ k Mn (c g)).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ k₀ * ψ ((n.factorial : ℚ)⁻¹) * (lam ^ k * z) ^ n) • N ^ n := by
      unfold kap
      rw [map_sum_smul_pow Θ (fun n => algebraMap (Ainf l) (Per.Acris l) (Per.zA l (ecoef l k₀ k n))), hNk]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h1 : Θ (algebraMap (Ainf l) (Per.Acris l) (Per.zA l (ecoef l k₀ k n))) =
          (l : Per.BdRp l ⧸ I) ^ k₀ * ψ ((n.factorial : ℚ)⁻¹) * (lam ^ k) ^ n := by
        simp only [Θ, RingHom.comp_apply, hj]
        rw [aDp_zA_ecoef C (hk n (Finset.mem_range.1 hn))]
        simp only [ψ, lam, map_mul, map_pow, map_natCast, RingHom.comp_apply]
      have h2 : Θ (algebraMap (Ainf l) (Per.Acris l) (Per.zA l (c g)) * C.t) = z := by
        simp only [Θ, z, RingHom.comp_apply, map_mul, hj]
      rw [h1, h2]
      congr 1
      ring
    have hpv : lam ^ (k' + k) * (l : Per.BdRp l ⧸ I) ^ k' = lam ^ k := by
      have hl : lam * (l : Per.BdRp l ⧸ I) = 1 := by
        have h := congrArg ψ (inv_mul_cancel₀ (by exact_mod_cast (Fact.out : l.Prime).ne_zero : (l : ℚ) ≠ 0))
        rw [map_mul, map_natCast, map_one] at h
        exact h
      rw [pow_add, mul_comm (lam ^ k'), mul_assoc, ← mul_pow, hl, one_pow, mul_one]
    have hz : (kap C bk k₀ k Mn (c g) * (Λ.map φ).map (sigA (g : GQ l)) -
        (l : Per.Acris l) ^ k₀ • Λ.map φ).map Θ = 0 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, map_smul_matrix, eK, e1, e0,
        texp_cocycle ψ N hN _ _ _ _ _ z Y hpv, map_pow, map_natCast, sub_self]
    have hij := congrFun (congrFun hz i) j
    rw [Matrix.map_apply] at hij
    exact (Ideal.Quotient.eq_zero_iff_mem).1 hij
end GlobalTheory.SstPer.Cob
