-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.dRhoPoly_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:24:29.485067+00:00
-- url     : https://prove2.me/submissions/f1221eff-d995-48e6-92b7-ba45d837f40e

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_7d.hex_7a.Thm_Formalism_IndefR_Fock_Der_pt_X_mul
import Theorems.hex_9d.hex_98.Thm_Formalism_IndefR_Fock_Der_expand_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_45.hex_d0.Thm_Formalism_IndefR_Fock_Alg_ccrDerivAt
import Theorems.hex_4c.hex_d9.Thm_Formalism_IndefR_Fock_Alg_ccrMemAbs
import Theorems.hex_2d.hex_5a.Thm_Formalism_IndefR_Fock_CCR_aMinusAll_eq
import Theorems.hex_38.hex_c9.Thm_Formalism_IndefR_Fock_CCR_aPlusAll_eq
import Theorems.hex_75.hex_3e.Thm_Formalism_IndefR_Fock_CCR_fockScale_pos
import Theorems.hex_f3.hex_86.Thm_Formalism_IndefR_Fock_Final_ccrTheta_of_drho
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
open Classical
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) : DRhoPoly D := by
  intro hLine ψ θ S T sS sT BS BT pS pT hP τ f hf hvac z P
  have hstd := hP.std
  have hinf := hP.inf
  have hccr := Formalism.IndefR.Fock.Final.ccrTheta_of_drho hT hL hC hLine ψ θ S T sS sT BS BT pS pT hP
  simp only [pureTensorO]
  set aP := aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT with haP
  set aM := aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT with haM
  have hF : IsThetaFunO ψ S T (pureTensorL aP f P) := ccrMemAbs _ aP aM f hccr hf P
  obtain ⟨hadd, hsm, -⟩ := hL ψ θ hstd hinf hLine S T τ
  have hfs : (fockScale D τ : ℂ) ≠ 0 := by exact_mod_cast (fockScale_pos D τ).ne'
  have h0 : ∀ G, IsThetaFunO ψ S T G → dRho (heisO ψ S T) θ τ 0 G = 0 := by
    intro G hG
    have := hadd 0 0 G hG
    rw [add_zero] at this
    have h' : dRho (heisO ψ S T) θ τ 0 G + dRho (heisO ψ S T) θ τ 0 G = dRho (heisO ψ S T) θ τ 0 G + 0 := by
      rw [add_zero]; exact this.symm
    exact add_left_cancel h'
  have hsum : ∀ (s : Finset (Fin T.rank × Fin S.rank)) (g : Fin T.rank × Fin S.rank → Matrix (Fin T.rank) (Fin S.rank) ℂ),
      dRho (heisO ψ S T) θ τ (∑ b ∈ s, g b) (pureTensorL aP f P) =
        ∑ b ∈ s, dRho (heisO ψ S T) θ τ (g b) (pureTensorL aP f P) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using h0 _ hF
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ _ _ hF, ih]

  have hvac' : ∀ l : Fin T.rank × Fin S.rank, aM (τ, l.1, l.2) f = 0 := by
    intro l
    funext x
    have := congrFun (hvac (unitMap (BS τ) (BT τ) l.1 l.2)) x
    simp only [haM, aMinusAll, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [show annih (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) (unitMap (BS τ) (BT τ) l.1 l.2) f x = 0 from this,
      mul_zero]
  have hP1 : ∀ l : Fin T.rank × Fin S.rank, aP (τ, l.1, l.2) (pureTensorL aP f P) =
      pureTensorL aP f (MvPolynomial.X (τ, l.1, l.2) * P) := fun l => (pt_X_mul hccr hf _ P).symm
  have hM1 : ∀ l : Fin T.rank × Fin S.rank, aM (τ, l.1, l.2) (pureTensorL aP f P) =
      pureTensorL aP f (MvPolynomial.pderiv (τ, l.1, l.2) P) := fun l => ccrDerivAt _ aP aM f hccr hf _ (hvac' l) P
  have hu : ∀ l : Fin T.rank × Fin S.rank, dRho (heisO ψ S T) θ τ (unitMap (BS τ) (BT τ) l.1 l.2) (pureTensorL aP f P) =
      ((fockScale D τ : ℂ) / 2) • (pureTensorL aP f (MvPolynomial.X (τ, l.1, l.2) * P) -
        pureTensorL aP f (MvPolynomial.pderiv (τ, l.1, l.2) P)) := by
    intro l
    rw [← hP1, ← hM1]
    funext x
    have e1 := congrFun (aPlusAll_eq (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT (τ, l.1, l.2)
      (pureTensorL aP f P)) x
    have e2 := congrFun (aMinusAll_eq (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT (τ, l.1, l.2)
      (pureTensorL aP f P)) x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1 e2 ⊢
    rw [show aP (τ, l.1, l.2) (pureTensorL aP f P) x = _ from e1, show aM (τ, l.1, l.2) (pureTensorL aP f P) x = _ from e2]
    field_simp
    ring
  have hJu : ∀ l : Fin T.rank × Fin S.rank, dRho (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) l.1 l.2))
      (pureTensorL aP f P) = ((fockScale D τ : ℂ) / 2 * Complex.I) • (pureTensorL aP f (MvPolynomial.X (τ, l.1, l.2) * P) +
        pureTensorL aP f (MvPolynomial.pderiv (τ, l.1, l.2) P)) := by
    intro l
    rw [← hP1, ← hM1]
    funext x
    have e1 := congrFun (aPlusAll_eq (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT (τ, l.1, l.2)
      (pureTensorL aP f P)) x
    have e2 := congrFun (aMinusAll_eq (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT (τ, l.1, l.2)
      (pureTensorL aP f P)) x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1 e2 ⊢
    rw [show aP (τ, l.1, l.2) (pureTensorL aP f P) x = _ from e1, show aM (τ, l.1, l.2) (pureTensorL aP f P) x = _ from e2]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  conv_lhs => rw [expand_unit (hP.onbS τ) (hP.onbT τ) z]
  rw [hsum]
  simp only [hadd _ _ _ hF, hsm _ _ _ hF, hu, hJu]

  simp only [dzPol, MvPolynomial.C_mul', map_smul, map_sum, map_sub, smul_mul_assoc]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  set ζ := fCoord (BS τ) (BT τ) (pS τ) (pT τ) z l
  have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hcζ : starRingEnd ℂ ζ = (ζ.re : ℂ) - (ζ.im : ℂ) * Complex.I := by
    conv_lhs => rw [hζ]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hcζ]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (-((fockScale D τ : ℂ) / 2) * pureTensorL aP f (MvPolynomial.X (τ, l.1, l.2) * P) x) * hζ
end Formalism.IndefR.Fock.Der
