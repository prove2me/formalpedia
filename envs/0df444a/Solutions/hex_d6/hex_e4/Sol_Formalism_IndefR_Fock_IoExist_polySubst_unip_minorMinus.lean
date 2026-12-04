-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.polySubst_unip_minorMinus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:05.758756+00:00
-- url     : https://prove2.me/submissions/5eb22413-126b-40f4-bfe3-188178b8f46b

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_77.hex_d1.Thm_Formalism_IndefR_Fock_IoExist_sum_fin_trunc
import Theorems.hex_b1.hex_f1.Thm_Formalism_IndefR_Fock_IoExist_sum_fin_trunc_top
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6c.hex_28.Thm_Formalism_IndefR_Datum_polySubst_X
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
open Formalism.IndefR.FockModel₂
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (p : D.what₂.Tau → ℕ) (u₁ : complexSquareMatrixFamily D p) (u₂ : complementBlockMatrixFamily D m p)
    (u : HFam D n) (hu₂ : ∀ τ, IsUpperUni (u₂ τ)) (hu : ∀ τ, IsLowerUni (u τ)) (τ : D.what₂.Tau) (k : ℕ)
    (hkn : k ≤ n) (hkm : p τ + k ≤ m) :
    polySubst p u₁ u₂ u (minorMinus τ (p τ) k : MvPolynomial (FVar D m n) ℂ) = minorMinus τ (p τ) k := by
  unfold minorMinus
  rw [AlgHom.map_det]
  set A : Matrix (Fin k) (Fin k) (MvPolynomial (FVar D m n) ℂ) :=
    Matrix.of fun α β : Fin k => (varF τ (p τ + β) (n - k + α) : MvPolynomial (FVar D m n) ℂ) with hAdef
  set L : Matrix (Fin k) (Fin k) (MvPolynomial (FVar D m n) ℂ) :=
    Matrix.of fun α γ : Fin k => MvPolynomial.C ((u τ)ᵀ ⟨n - k + α, by omega⟩ ⟨n - k + γ, by omega⟩) with hL
  set U : Matrix (Fin k) (Fin k) (MvPolynomial (FVar D m n) ℂ) :=
    Matrix.of fun δ β : Fin k => MvPolynomial.C (starRingEnd ℂ (u₂ τ ⟨δ, by omega⟩ ⟨β, by omega⟩)) with hU
  have hA : (polySubst p u₁ u₂ u).mapMatrix A = L * A * U := by
    refine Matrix.ext fun α β => ?_
    have hα := α.isLt
    have hβ := β.isLt
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, hAdef, Matrix.of_apply, varF,
      dif_pos (⟨by omega, by omega⟩ : p τ + (β : ℕ) < m ∧ n - k + (α : ℕ) < n), polySubst_X]
    unfold substVar
    rw [dif_neg (show ¬ ((⟨p τ + β, by omega⟩ : Fin m) : ℕ) < p τ by simp only; omega)]
    unfold zMinusS zMinus
    dsimp only
    simp only [Nat.add_sub_cancel_left]
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_trunc (R := MvPolynomial (FVar D m n) ℂ) (k := k) (by omega)]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      have hδ := δ.isLt
      rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_trunc_top (R := MvPolynomial (FVar D m n) ℂ) (k := k) hkn]
      · rfl
      · intro c hc
        have := (hu τ ⟨n - k + α, by omega⟩ c).1 (Fin.lt_def.mpr (by simp only; omega))
        simp only [Matrix.transpose_apply] at this
        simp [Matrix.map_apply, this]
    · intro b' hb'
      have := (hu₂ τ b' ⟨β, by omega⟩).1 (Fin.lt_def.mpr (by simp only; omega))
      simp [Matrix.map_apply, this]
  have hLt : L.BlockTriangular id := fun i j hij => by
    have := (hu τ ⟨n - k + i, by omega⟩ ⟨n - k + j, by omega⟩).1 (Fin.lt_def.mpr (by simp only [id] at hij ⊢; omega))
    simp only [Matrix.transpose_apply] at this
    simp [hL, this]
  have hUt : U.BlockTriangular id := fun i j hij => by
    have := (hu₂ τ ⟨i, by omega⟩ ⟨j, by omega⟩).1 (Fin.lt_def.mpr (by simp only; exact hij))
    simp [hU, this]
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_of_upperTriangular hLt, Matrix.det_of_upperTriangular hUt]
  have h1 : ∏ i, L i i = 1 := Finset.prod_eq_one fun i _ => by
    have := (hu τ ⟨n - k + i, by omega⟩ ⟨n - k + i, by omega⟩).2 rfl
    simp only [Matrix.transpose_apply] at this
    simp [hL, this]
  have h2 : ∏ i, U i i = 1 := Finset.prod_eq_one fun i _ => by
    have := (hu₂ τ ⟨i, by omega⟩ ⟨i, by omega⟩).2 rfl
    simp [hU, this]
  rw [h1, h2, one_mul, mul_one]
end Formalism.IndefR.Fock.IoExist
