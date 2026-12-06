-- Prove2me | solution 1 for GlobalTheory.CrisSec.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:05.67863+00:00
-- url     : https://prove2.me/submissions/e2e38c0d-65aa-4346-86bf-4a1bdfda5a02

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
import Theorems.hex_95.hex_1a.Thm_GlobalTheory_CrisSec_T_zero
import Theorems.hex_25.hex_6e.Thm_GlobalTheory_CrisSec_T_succ
import Theorems.hex_8f.hex_11.Thm_P2M_GlobalTheory_CrisSec_map_smul__a5f03e9b85c6
import Theorems.hex_97.hex_16.Thm_P2M_GlobalTheory_CrisSec_map_sub__7774c4b341d4
import Theorems.hex_70.hex_08.Thm_GlobalTheory_CrisSec_map_one_smul
import Theorems.hex_9f.hex_b8.Thm_GlobalTheory_CrisSec_smul_canc
import Theorems.hex_2c.hex_7b.Thm_GlobalTheory_CrisSec_haus
import Theorems.hex_d9.hex_50.Thm_GlobalTheory_CrisSec_comm_of_mul
import Theorems.hex_8d.hex_16.Thm_GlobalTheory_CrisSec_tseq
import Theorems.hex_01.hex_98.Thm_GlobalTheory_CrisSec_shift
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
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
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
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
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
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


attribute [local simp] GlobalTheory.CrisSec.T_zero

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CrisSec
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CrisSec
theorem _root_.solution (l q N : ℕ) (hl : ∀ x : R, (l : R) * x = 0 → x = 0) (hc : IsAdicComplete (Ideal.span {(l : R)}) R)
    (φ : R →+* R) (u : R) (hu : φ u = u ^ q) (hq : 0 < q) (α α' β β' Γ : Matrix (Fin d) (Fin d) R)
    (hα : α * α' = ((l : R) ^ (2 * N)) • 1) (hβ : β * β' = ((l : R) ^ (2 * N)) • 1)
    (hΓ : (l : R) • (α - β) = u ^ q • Γ) (n₀ : ℕ)
    (hn₀ : ∀ n, n₀ ≤ n → (l : R) ^ ((2 * N + 1) * (n + 1) + 1) ∣ u ^ (q ^ (n + 1) - 1)) :
    ∃ (k : ℕ) (Q Q' : Matrix (Fin d) (Fin d) R), Q * Q' = (l : R) ^ (2 * k) • 1 ∧
      (∃ Y, Q - (l : R) ^ k • 1 = u • Y) ∧ (∃ Y, Q' - (l : R) ^ k • 1 = u • Y) ∧ Q * β = α * Q.map φ := by
  set D : R := (l : R) ^ (2 * N) with hDdef
  have hα' : α' * α = D • 1 := comm_of_mul hl _ hα
  have hβ' : β' * β = D • 1 := comm_of_mul hl _ hβ
  have hφl : ∀ m : ℕ, φ ((l : R) ^ m) = (l : R) ^ m := fun m => by simp
  have hφD : φ D = D := hφl _
  have hΓ1 : (l : R) • (α * β' - D • 1) = u ^ q • (Γ * β') := by
    rw [← hβ, ← Matrix.sub_mul, ← smul_mul_assoc, hΓ, smul_mul_assoc]
  have hΓ2 : (l : R) • (β * α' - D • 1) = u ^ q • (-Γ * α') := by
    have e : β * α' - D • 1 = -((α - β) * α') := by rw [← hα, Matrix.sub_mul]; abel
    rw [e, smul_neg, ← smul_mul_assoc, hΓ, smul_mul_assoc, Matrix.neg_mul, smul_neg]
  have step : ∀ (x y G0 : Matrix (Fin d) (Fin d) R), (l : R) • (x * y - D • 1) = u ^ q • G0 →
      ∀ n, n₀ ≤ n → ∃ H, T φ x y (n + 1) - (l : R) ^ (2 * N) • T φ x y n =
        ((l : R) ^ ((2 * N + 1) * (n + 1)) * u) • H := by
    intro x y G0 hG n hn
    obtain ⟨⟨G, hG'⟩, -⟩ := tseq l q N φ u hu hq x y G0 hG n
    obtain ⟨w, hw⟩ := hn₀ n hn
    refine ⟨w • G, smul_canc hl 1 ?_⟩
    rw [pow_one, hG', smul_smul, smul_smul]
    congr 1
    have e : u ^ (q ^ (n + 1)) = u * u ^ (q ^ (n + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hq)]
    rw [e, hw]; ring
  obtain ⟨S, Sf, hS, hSl, hS0⟩ := shift hl hc N n₀ u (T φ α β') (step α β' _ hΓ1)
  obtain ⟨S', Sf', hS', hSl', hS0'⟩ := shift hl hc N n₀ u (T φ β α') (step β α' _ hΓ2)
  have hTT : ∀ n, T φ α β' n * T φ β α' n = (D ^ (2 * n)) • (1 : Matrix (Fin d) (Fin d) R) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [T_succ, T_succ]
      calc α * (T φ α β' n).map φ * β' * (β * (T φ β α' n).map φ * α')
          = α * ((T φ α β' n).map φ * (β' * β) * (T φ β α' n).map φ) * α' := by
            simp only [Matrix.mul_assoc]
        _ = D • (α * (T φ α β' n * T φ β α' n).map φ * α') := by
          rw [hβ', Matrix.map_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = _ := by
          rw [ih, map_one_smul, map_pow, hφD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hα]
          simp only [smul_smul]
          congr 1; ring
  have hTf : ∀ (x y x' : Matrix (Fin d) (Fin d) R), y * x' = D • 1 → ∀ n,
      T φ x y (n + 1) * x' = D • (x * (T φ x y n).map φ) := by
    intro x y x' h n
    rw [T_succ, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  have hSf : ∀ (x y x' : Matrix (Fin d) (Fin d) R) (Sf : ℕ → Matrix (Fin d) (Fin d) R), y * x' = D • 1 →
      (∀ j, D ^ j • Sf j = T φ x y (n₀ + j)) → ∀ j, Sf (j + 1) * x' = x * (Sf j).map φ := by
    intro x y x' Sf h hS j
    apply smul_canc hl (2 * N * (j + 1))
    rw [pow_mul, ← smul_mul_assoc, hS (j + 1), ← add_assoc, hTf x y x' h, ← hS j, map_smul', map_pow, hφD,
      Matrix.mul_smul, smul_smul, pow_succ']
  have hlim : ∀ (x x' : Matrix (Fin d) (Fin d) R) (Sf : ℕ → Matrix (Fin d) (Fin d) R) (S : Matrix (Fin d) (Fin d) R),
      (∀ j, Sf (j + 1) * x' = x * (Sf j).map φ) → (∀ j, ∃ Z, S - Sf j = (l : R) ^ j • Z) →
      S * x' = x * S.map φ := by
    intro x x' Sf S h hSl
    rw [← sub_eq_zero]
    apply haus hc.toIsHausdorff
    intro j
    obtain ⟨Z1, hZ1⟩ := hSl (j + 1)
    obtain ⟨Z2, hZ2⟩ := hSl j
    refine ⟨((l : R) • Z1) * x' - x * Z2.map φ, ?_⟩
    have e : S * x' - x * S.map φ = (S - Sf (j + 1)) * x' - x * (S - Sf j).map φ +
        (Sf (j + 1) * x' - x * (Sf j).map φ) := by
      rw [map_sub']; noncomm_ring
    rw [e, h j, sub_self, add_zero, hZ1, hZ2, map_smul', hφl, pow_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  have hQ := hlim α β Sf S (hSf α β' β Sf hβ' hS) hSl
  have hQ' := hlim β α Sf' S' (hSf β α' α Sf' hα' hS') hSl'
  have hSS : ∀ j, Sf j * Sf' j = (D ^ (2 * n₀)) • 1 := by
    intro j
    apply smul_canc hl (2 * N * (2 * j))
    have h1 : (D ^ j • Sf j) * (D ^ j • Sf' j) = D ^ (2 * (n₀ + j)) • 1 := by rw [hS, hS', hTT]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    rw [pow_mul, smul_smul, show D ^ (2 * j) * D ^ (2 * n₀) = D ^ (2 * (n₀ + j)) by ring, ← h1]
    congr 1; ring
  have hSS' : S * S' = (D ^ (2 * n₀)) • 1 := by
    rw [← sub_eq_zero]
    apply haus hc.toIsHausdorff
    intro j
    obtain ⟨Z1, hZ1⟩ := hSl j
    obtain ⟨Z2, hZ2⟩ := hSl' j
    refine ⟨Z1 * S' + Sf j * Z2, ?_⟩
    have e : S * S' - D ^ (2 * n₀) • 1 = (S - Sf j) * S' + Sf j * (S' - Sf' j) + (Sf j * Sf' j - D ^ (2 * n₀) • 1) := by
      noncomm_ring
    rw [e, hSS j, sub_self, add_zero, hZ1, hZ2, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  have hk : (l : R) ^ (n₀ + 2 * N * n₀) = (l : R) ^ n₀ * D ^ n₀ := by rw [hDdef, ← pow_mul, ← pow_add]
  have hT0 : Sf 0 = T φ α β' n₀ := by simpa using hS 0
  have hT0' : Sf' 0 = T φ β α' n₀ := by simpa using hS' 0
  refine ⟨n₀ + 2 * N * n₀, (l : R) ^ n₀ • S, (l : R) ^ n₀ • S', ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hSS', smul_smul, smul_smul]
    congr 1; rw [hDdef]; ring
  · obtain ⟨Y1, hY1⟩ := hS0
    obtain ⟨-, Y2, hY2⟩ := tseq l q N φ u hu hq α β' _ hΓ1 n₀
    refine ⟨(l : R) ^ n₀ • Y1 + Y2, ?_⟩
    have e : (l : R) ^ n₀ • S - ((l : R) ^ n₀ * D ^ n₀) • 1 =
        (l : R) ^ n₀ • (S - Sf 0) + (l : R) ^ n₀ • (T φ α β' n₀ - D ^ n₀ • 1) := by
      rw [hT0, ← smul_add, sub_add_sub_cancel, smul_sub, smul_smul]
    rw [hk, e, hY1, hY2, smul_add, smul_comm]
  · obtain ⟨Y1, hY1⟩ := hS0'
    obtain ⟨-, Y2, hY2⟩ := tseq l q N φ u hu hq β α' _ hΓ2 n₀
    refine ⟨(l : R) ^ n₀ • Y1 + Y2, ?_⟩
    have e : (l : R) ^ n₀ • S' - ((l : R) ^ n₀ * D ^ n₀) • 1 =
        (l : R) ^ n₀ • (S' - Sf' 0) + (l : R) ^ n₀ • (T φ β α' n₀ - D ^ n₀ • 1) := by
      rw [hT0', ← smul_add, sub_add_sub_cancel, smul_sub, smul_smul]
    rw [hk, e, hY1, hY2, smul_add, smul_comm]
  · rw [Matrix.smul_mul, hQ, map_smul', hφl, Matrix.mul_smul]
end GlobalTheory.CrisSec
