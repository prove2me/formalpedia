-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.fockDerO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:36:59.056128+00:00
-- url     : https://prove2.me/submissions/69f384e8-1e20-44cd-8a19-cfcf641d9707

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_f2.hex_8d.Thm_Formalism_IndefR_Fock_Der_pt_C
import Theorems.hex_77.hex_74.Thm_Formalism_IndefR_Fock_Der_pt_one
import Theorems.hex_63.hex_74.Thm_Formalism_IndefR_Fock_Der_pt_C_mul
import Theorems.hex_7d.hex_7a.Thm_Formalism_IndefR_Fock_Der_pt_X_mul
import Theorems.hex_c6.hex_f6.Thm_Formalism_IndefR_Fock_Der_quadOp_add
import Theorems.hex_23.hex_26.Thm_Formalism_IndefR_Fock_Der_quadOp_C_mul
import Theorems.hex_28.hex_36.Thm_Formalism_IndefR_Fock_Der_quadOp_zero
import Theorems.hex_f2.hex_80.Thm_Formalism_IndefR_Fock_Der_quadOp_X_far
import Theorems.hex_0e.hex_8f.Thm_Formalism_IndefR_Fock_Der_creaPol
import Theorems.hex_95.hex_e5.Thm_Formalism_IndefR_Fock_Der_annihPolOne
import Theorems.hex_bf.hex_5b.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_mem
import Theorems.hex_b3.hex_ae.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_linear
import Theorems.hex_15.hex_bf.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_orthogonal
import Theorems.hex_f1.hex_eb.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_pure_tensor
import Theorems.hex_6d.hex_64.Thm_Formalism_IndefR_Fock_Der_int_sesq_adj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4c.hex_d9.Thm_Formalism_IndefR_Fock_Alg_ccrMemAbs
import Theorems.hex_38.hex_c9.Thm_Formalism_IndefR_Fock_CCR_aPlusAll_eq
import Theorems.hex_79.hex_07.Thm_Formalism_IndefR_Fock_CCR_derived_action_linear_combination
import Theorems.hex_db.hex_b4.Thm_Formalism_IndefR_Fock_CCR_theta_add_smul
import Theorems.hex_f3.hex_86.Thm_Formalism_IndefR_Fock_Final_ccrTheta_of_drho
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
set_option maxHeartbeats 1000000
open Classical
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) (hA : QuadCommPol D) (hF : FCoordFacts)
    (hB : DRhoPoly D) (hH : HeisFarDRho D) (hS : OmSmoothO D) (hDR : OmDerDRho D) (hFar : OmDerFar D)
    (hSk : OmDerSkew D) (hV : VacSchur D) : FockDerO D := by
  intro hLine ψ θ S T sS sT BS BT pS pT χS χT om hP hW τ XS XT hXS hXT
  simp only [pureTensorO]
  have hstd := hP.std
  have hinf := hP.inf
  have hccr := Formalism.IndefR.Fock.Final.ccrTheta_of_drho hT hL hC hLine ψ θ S T sS sT BS BT pS pT hP
  set aP := aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT with haP
  set aM := aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT with haM
  set δ := dOm om θ τ XS XT with hδ
  set Q := quadOp τ (sS τ) (BS τ) XS (sT τ) (BT τ) XT (pS τ) (pT τ) with hQ
  set Dz : Matrix (Fin T.rank) (Fin S.rank) ℂ → MvPolynomial (FVar D T.rank S.rank) ℂ →
      MvPolynomial (FVar D T.rank S.rank) ℂ := fun z => dzPol τ (BS τ) (BT τ) (pS τ) (pT τ) z with hDz
  set A := adX XS XT with hAd
  set Jt := cplxO (sS τ) (sT τ) with hJt
  set N := nCoef (sS τ) (BS τ) XS (sT τ) (BT τ) XT (pS τ) (pT τ) with hN
  set pt : (WO S T → ℂ) → MvPolynomial (FVar D T.rank S.rank) ℂ →ₗ[ℂ] (WO S T → ℂ) := fun f => pureTensorL aP f
    with hpt

  have hd : ∀ τ' z F, IsThetaFunO ψ S T F → IsThetaFunO ψ S T (dRho (heisO ψ S T) θ τ' z F) :=
    fun τ' z F hF => (hT ψ θ hstd hinf hLine S T τ' z F hF).1
  have hlin : ∀ τ' z (F G : WO S T → ℂ), IsThetaFunO ψ S T F → IsThetaFunO ψ S T G → ∀ a b : ℂ,
      dRho (heisO ψ S T) θ τ' z (a • F + b • G) =
        a • dRho (heisO ψ S T) θ τ' z F + b • dRho (heisO ψ S T) θ τ' z G :=
    fun τ' z F G hF hG a b => derived_action_linear_combination (θ := θ) hL hstd hinf hLine τ' z hF hG a b
  have hdiff : ∀ F, IsThetaFunO ψ S T F → ∀ x,
      DifferentiableAt ℝ (fun t : ℝ => om (oneP θ S τ XS t, oneP θ T τ XT t) F x) 0 :=
    fun F hF => (hS hLine ψ θ S T χS χT om hinf hW τ XS XT hXS hXT F hF).1
  have hδth : ∀ F, IsThetaFunO ψ S T F → IsThetaFunO ψ S T (δ F) :=
    fun F hF => (hS hLine ψ θ S T χS χT om hinf hW τ XS XT hXS hXT F hF).2
  have hδlin : ∀ (F G : WO S T → ℂ) (a b : ℂ), IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      δ (a • F + b • G) = a • δ F + b • δ G := by
    intro F G a b hF hG
    funext x
    simp only [hδ, dOm, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (((hdiff F hF x).hasDerivAt.const_mul a).add ((hdiff G hG x).hasDerivAt.const_mul b)).deriv
  have hδ0 : δ 0 = 0 := by
    funext x
    simp [hδ, dOm]
  have hdr : ∀ τ' z F, IsThetaFunO ψ S T F →
      δ (dRho (heisO ψ S T) θ τ' z F) - dRho (heisO ψ S T) θ τ' z (δ F) =
        if τ' = τ then dRho (heisO ψ S T) θ τ (A z) F else 0 :=
    fun τ' z F hF => hDR hLine ψ θ S T χS χT om hinf hW τ XS XT hXS hXT τ' z F hF
  have hfar : ∀ w : WO S T, compAt θ τ w = 0 → ∀ F, IsThetaFunO ψ S T F →
      δ (heisO ψ S T w F) = heisO ψ S T w (δ F) :=
    fun w hw F hF => hFar hLine ψ θ S T χS χT om hinf hW τ XS XT hXS hXT w hw F hF
  have hb : ∀ f, IsThetaFunO ψ S T f → IsFockVacAt (heisO ψ S T) θ τ Jt f → ∀ z P,
      dRho (heisO ψ S T) θ τ z (pt f P) = pt f (Dz z P) :=
    fun f hf hv z P => hB hLine ψ θ S T sS sT BS BT pS pT hP τ f hf hv z P
  have ha : ∀ z P, Q (Dz z P) - Dz z (Q P) = Dz (A z) P :=
    fun z P => hA T.rank S.rank (pS τ) (pT τ) τ (gramAt D S τ) (sS τ) (BS τ) XS (gramAt D T τ) (sT τ) (BT τ) XT
      (hP.onbS τ) (hP.onbT τ) hXS hXT z P
  have hQlin : ∀ (a b : ℂ) P P', Q (MvPolynomial.C a * P + MvPolynomial.C b * P') =
      MvPolynomial.C a * Q P + MvPolynomial.C b * Q P' := fun a b P P' => by
    simp only [hQ, quadOp_add, quadOp_C_mul]
  have hpt_mem : ∀ f, IsThetaFunO ψ S T f → ∀ P, IsThetaFunO ψ S T (pt f P) :=
    fun f hf P => ccrMemAbs _ aP aM f hccr hf P
  have hptX : ∀ f, IsThetaFunO ψ S T f → ∀ l P, pt f (MvPolynomial.X l * P) = aP l (pt f P) :=
    fun f hf l P => pt_X_mul hccr hf l P

  set q1 : (WO S T → ℂ) → (WO S T → ℂ) := q1Op aP τ N with hq1
  have hq1pt : ∀ f, IsThetaFunO ψ S T f → pt f (Q 1) = q1 f := fun f hf => quadratic_operator_pure_tensor hccr hf τ _ _ _ _ _ _ _ _
  have hq1th : ∀ f, IsThetaFunO ψ S T f → IsThetaFunO ψ S T (q1 f) := fun f hf => quadratic_operator_mem hccr τ N hf
  set Φ : (WO S T → ℂ) → (WO S T → ℂ) := fun F => δ F - q1 F with hΦ

  have haPheis : ∀ w : WO S T, compAt θ τ w = 0 → ∀ (k : Fin T.rank × Fin S.rank) F, IsThetaFunO ψ S T F →
      aP (τ, k.1, k.2) (heisO ψ S T w F) = heisO ψ S T w (aP (τ, k.1, k.2) F) := by
    intro w hw k F hF
    simp only [haP, aPlusAll_eq]
    rw [hH ψ θ hstd hinf hLine S T τ w hw _ F hF, hH ψ θ hstd hinf hLine S T τ w hw _ F hF]
    funext x
    simp only [heisO, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hq1heis : ∀ w : WO S T, compAt θ τ w = 0 → ∀ F, IsThetaFunO ψ S T F →
      q1 (heisO ψ S T w F) = heisO ψ S T w (q1 F) := by
    intro w hw F hF
    have e : ∀ p : (Fin T.rank × Fin S.rank) × (Fin T.rank × Fin S.rank),
        aP (τ, p.1.1, p.1.2) (aP (τ, p.2.1, p.2.2) (heisO ψ S T w F)) =
          heisO ψ S T w (aP (τ, p.1.1, p.1.2) (aP (τ, p.2.1, p.2.2) F)) := fun p => by
      rw [haPheis w hw p.2 F hF, haPheis w hw p.1 _ (hccr.memP _ F hF)]
    simp only [hq1, q1Op, e]
    funext x
    simp only [heisO, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

  have hq1lin : ∀ f g (c : ℂ), IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → q1 (f + c • g) = q1 f + c • q1 g :=
    fun f g c hf hg => quadratic_operator_linear hccr τ N hf hg c
  have hΦlin : ∀ f g (c : ℂ), IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ g →
      Φ (f + c • g) = Φ f + c • Φ g := by
    intro f g c hf hg
    have e1 : δ (f + c • g) = δ f + c • δ g := by simpa using hδlin f g 1 c hf.1 hg.1
    simp only [hΦ]
    rw [e1, hq1lin f g c hf.1 hg.1, smul_sub]
    abel
  have hΦheis : ∀ w : WO S T, compAt θ τ w = 0 → ∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f →
      Φ (heisO ψ S T w f) = heisO ψ S T w (Φ f) := by
    intro w hw f hf
    simp only [hΦ]
    rw [hfar w hw f hf.1, hq1heis w hw f hf.1]
    funext x
    simp only [heisO, Pi.sub_apply]
    ring

  have hΦvac : ∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ (Φ f) := by
    intro f hf
    have hft := hf.1
    have hΦth : IsThetaFunO ψ S T (Φ f) := by
      have := theta_add_smul (hδth f hft) (hq1th f hft) (-1)
      simpa [hΦ, sub_eq_add_neg] using this
    refine ⟨hΦth, fun z => ?_⟩

    have hpol : Dz z (Q 1) + MvPolynomial.C Complex.I * Dz (Jt z) (Q 1) =
        -(Dz (A z) 1 + MvPolynomial.C Complex.I * Dz (A (Jt z)) 1) := by
      have h1 := ha z 1
      have h2 := ha (Jt z) 1
      have h0 := annihPolOne hF (hP.onbS τ) (hP.onbT τ) τ z
      have h3 : Q (Dz z 1) + MvPolynomial.C Complex.I * Q (Dz (Jt z) 1) = 0 := by
        have := hQlin 1 Complex.I (Dz z 1) (Dz (Jt z) 1)
        simp only [map_one, one_mul] at this
        rw [← this]
        have h0' : Dz z 1 + MvPolynomial.C Complex.I * Dz (Jt z) 1 = 0 := h0
        rw [h0', hQ, quadOp_zero]
      linear_combination (-1 : MvPolynomial (FVar D T.rank S.rank) ℂ) * h1 + (-MvPolynomial.C Complex.I) * h2 + h3
    have E6 : dRho (heisO ψ S T) θ τ z (q1 f) + Complex.I • dRho (heisO ψ S T) θ τ (Jt z) (q1 f) =
        -(dRho (heisO ψ S T) θ τ (A z) f + Complex.I • dRho (heisO ψ S T) θ τ (A (Jt z)) f) := by
      rw [← hq1pt f hft, hb f hft hf.2, hb f hft hf.2]
      have e := congrArg (pt f) hpol
      rw [map_add, map_neg, map_add, hpt, pt_C_mul, pt_C_mul] at e
      have eA : dRho (heisO ψ S T) θ τ (A z) f = pt f (Dz (A z) 1) := by
        have := hb f hft hf.2 (A z) 1; rwa [hpt, pt_one] at this
      have eAJ : dRho (heisO ψ S T) θ τ (A (Jt z)) f = pt f (Dz (A (Jt z)) 1) := by
        have := hb f hft hf.2 (A (Jt z)) 1; rwa [hpt, pt_one] at this
      rw [eA, eAJ]
      simpa [hpt] using e
    have E1 := hdr τ z f hft
    have E2 := hdr τ (Jt z) f hft
    rw [if_pos rfl] at E1 E2
    have E3 : δ (dRho (heisO ψ S T) θ τ z f) + Complex.I • δ (dRho (heisO ψ S T) θ τ (Jt z) f) = 0 := by
      have := hδlin _ _ 1 Complex.I (hd τ z f hft) (hd τ (Jt z) f hft)
      simp only [one_smul] at this
      rw [← this]
      have hz : dRho (heisO ψ S T) θ τ z f + Complex.I • dRho (heisO ψ S T) θ τ (Jt z) f = 0 := hf.2 z
      rw [hz, hδ0]
    have E4 : dRho (heisO ψ S T) θ τ z (Φ f) =
        dRho (heisO ψ S T) θ τ z (δ f) - dRho (heisO ψ S T) θ τ z (q1 f) := by
      have := hlin τ z _ _ (hδth f hft) (hq1th f hft) 1 (-1)
      simpa [hΦ, sub_eq_add_neg] using this
    have E5 : dRho (heisO ψ S T) θ τ (Jt z) (Φ f) =
        dRho (heisO ψ S T) θ τ (Jt z) (δ f) - dRho (heisO ψ S T) θ τ (Jt z) (q1 f) := by
      have := hlin τ (Jt z) _ _ (hδth f hft) (hq1th f hft) 1 (-1)
      simpa [hΦ, sub_eq_add_neg] using this
    show dRho (heisO ψ S T) θ τ z (Φ f) + Complex.I • dRho (heisO ψ S T) θ τ (Jt z) (Φ f) = 0
    funext x
    have e1 := congrFun E1 x
    have e2 := congrFun E2 x
    have e3 := congrFun E3 x
    have e4 := congrFun E4 x
    have e5 := congrFun E5 x
    have e6 := congrFun E6 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 ⊢
    linear_combination e4 + Complex.I * e5 - e1 - Complex.I * e2 + e3 - e6

  have hskewΦ : ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
      ∀ f g, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ g →
        ∫ w in 𝓕, Φ f w * starRingEnd ℂ (g w) ∂μ = -∫ w in 𝓕, f w * starRingEnd ℂ (Φ g w) ∂μ := by
    intro μ 𝓕 hcov f g hf hg
    obtain ⟨hs, adj1, adj2⟩ := int_sesq_adj hT hL hC hLine hP hcov
    have hvac0 : ∀ F, IsFockVacAt (heisO ψ S T) θ τ Jt F → ∀ k : Fin T.rank × Fin S.rank, aM (τ, k.1, k.2) F = 0 := by
      intro F hF k
      funext x
      have := congrFun (hF (unitMap (BS τ) (BT τ) k.1 k.2)) x
      simp only [haM, aMinusAll, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [show annih (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) (unitMap (BS τ) (BT τ) k.1 k.2) F x = 0 from this,
        mul_zero]
    obtain ⟨e1, -⟩ := quadratic_operator_orthogonal hccr hs adj1 adj2 τ N hf.1 hg.1 (hvac0 f hf.2) (hvac0 g hg.2)
    obtain ⟨-, e2⟩ := quadratic_operator_orthogonal hccr hs adj1 adj2 τ N hf.1 hg.1 (hvac0 f hf.2) (hvac0 g hg.2)
    have eδ : ipF μ 𝓕 (δ f) g = -ipF μ 𝓕 f (δ g) :=
      hSk hLine ψ θ S T χS χT om hinf hW τ XS XT hXS hXT μ 𝓕 hcov f g hf.1 hg.1
    have hΦe : ∀ F, Φ F = δ F + (-1 : ℂ) • q1 F := fun F => by
      simp only [hΦ, neg_one_smul, sub_eq_add_neg]
    have lΦ : ipF μ 𝓕 (Φ f) g = ipF μ 𝓕 (δ f) g - ipF μ 𝓕 (q1 f) g := by
      rw [hΦe, ((hs _ _ _ (-1) (hδth f hf.1) (hq1th f hf.1) hg.1)).1]
      ring
    have rΦ : ipF μ 𝓕 f (Φ g) = ipF μ 𝓕 f (δ g) - ipF μ 𝓕 f (q1 g) := by
      rw [hΦe, ((hs _ _ _ (-1) (hδth g hg.1) (hq1th g hg.1) hf.1)).2]
      simp only [map_neg, map_one]
      ring
    show ipF μ 𝓕 (Φ f) g = -ipF μ 𝓕 f (Φ g)
    rw [lΦ, rΦ, e1, e2, sub_zero, sub_zero]
    exact eδ
  obtain ⟨κ, hκ⟩ := hV hLine ψ θ S T sS sT BS BT pS pT hP τ Φ hΦvac hΦlin hΦheis hskewΦ

  have hkey : ∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → ∀ (l : FVar D T.rank S.rank) P,
      δ (aP l (pt f P)) - aP l (δ (pt f P)) = pt f (Q (MvPolynomial.X l * P) - MvPolynomial.X l * Q P) := by
    intro f hf l P
    obtain ⟨τ', i, c⟩ := l
    have hFt := hpt_mem f hf.1 P
    have hex : ∀ G, aP (τ', i, c) G = ((fockScale D τ' : ℂ)⁻¹) • dRho (heisO ψ S T) θ τ' (unitMap (BS τ') (BT τ') i c) G +
        (-((fockScale D τ' : ℂ)⁻¹) * Complex.I) •
          dRho (heisO ψ S T) θ τ' (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i c)) G :=
      fun G => aPlusAll_eq _ θ _ BS BT (τ', i, c) G
    rw [hex, hex, hδlin _ _ _ _ (hd _ _ _ hFt) (hd _ _ _ hFt)]
    have h1 := hdr τ' (unitMap (BS τ') (BT τ') i c) _ hFt
    have h2 := hdr τ' (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i c)) _ hFt
    by_cases hτ : τ' = τ
    · subst τ'
      rw [if_pos rfl] at h1 h2
      have hcr : ∀ R, MvPolynomial.X ((τ, i, c) : FVar D T.rank S.rank) * R =
          MvPolynomial.C ((fockScale D τ : ℂ)⁻¹) * Dz (unitMap (BS τ) (BT τ) i c) R +
            MvPolynomial.C (-((fockScale D τ : ℂ)⁻¹) * Complex.I) * Dz (Jt (unitMap (BS τ) (BT τ) i c)) R :=
        fun R => (creaPol hF (hP.onbS τ) (hP.onbT τ) τ i c R).symm
      have hpol : Q (MvPolynomial.X (τ, i, c) * P) - MvPolynomial.X (τ, i, c) * Q P =
          MvPolynomial.C ((fockScale D τ : ℂ)⁻¹) * Dz (A (unitMap (BS τ) (BT τ) i c)) P +
            MvPolynomial.C (-((fockScale D τ : ℂ)⁻¹) * Complex.I) * Dz (A (Jt (unitMap (BS τ) (BT τ) i c))) P := by
        rw [hcr P, hcr (Q P), hQlin, ← ha, ← ha]
        ring
      rw [hpol, map_add, hpt, pt_C_mul, pt_C_mul]
      rw [← hb f hf.1 hf.2, ← hb f hf.1 hf.2, ← h1, ← h2]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [if_neg hτ] at h1 h2
      have hpol : Q (MvPolynomial.X (τ', i, c) * P) - MvPolynomial.X (τ', i, c) * Q P = 0 := by
        rw [hQ, quadOp_X_far τ τ' hτ, sub_self]
      rw [hpol, map_zero]
      funext x
      have e1 := congrFun h1 x
      have e2 := congrFun h2 x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
      linear_combination ((fockScale D τ' : ℂ)⁻¹) * e1 + (-((fockScale D τ' : ℂ)⁻¹) * Complex.I) * e2
  refine ⟨κ, fun f hft hvac P x => ?_⟩
  have hf : IsVacTh ψ θ S T (sS τ) (sT τ) τ f := ⟨hft, hvac⟩
  have hΦf : δ f = q1 f + κ • f := by
    have := hκ f hf
    simp only [hΦ] at this
    rw [← this]
    abel
  have hind : ∀ P, δ (pt f P) = pt f (Q P) + κ • pt f P := by
    intro P
    induction P using MvPolynomial.induction_on
    next a =>
      have eC : Q (MvPolynomial.C a) = MvPolynomial.C a * Q 1 := by
        rw [hQ, ← quadOp_C_mul, mul_one]
      have eδ : δ (a • f) = a • δ f := by simpa using hδlin f f a 0 hft hft
      rw [eC, hpt]
      simp only
      rw [pt_C_mul, pt_C, eδ, hΦf]
      have := hq1pt f hft
      simp only [hpt] at this
      rw [this, smul_add, smul_comm]
    next p q hp hq =>
      have eQ : Q (p + q) = Q p + Q q := by rw [hQ]; exact quadOp_add _ _ _ _ _ _ _ _ _ p q
      have eδ := hδlin _ _ 1 1 (hpt_mem f hft p) (hpt_mem f hft q)
      simp only [one_smul] at eδ
      rw [eQ, map_add, map_add, eδ, hp, hq, smul_add]
      abel
    next p l hp =>
      rw [mul_comm p, hptX f hft]
      have e1 := hkey f hf l p
      rw [sub_eq_iff_eq_add] at e1
      rw [e1, hp, hccr.linP l κ _ _ (hpt_mem f hft _) (hpt_mem f hft p), ← hptX f hft, ← hptX f hft, map_sub]
      abel
  have hd0 := (hdiff _ (hpt_mem f hft P) x).hasDerivAt
  have e : pt f (Q P + κ • P) x = δ (pt f P) x := by
    rw [map_add, map_smul, hind P]
  rw [e]
  exact hd0
end Formalism.IndefR.Fock.Der
