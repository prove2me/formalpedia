-- Prove2me | solution 1 for Formalism.L2.Col.ctl_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:08.963534+00:00
-- url     : https://prove2.me/submissions/cb245310-63a3-433e-8b0c-37b520f30acd

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_07.hex_49.Thm_Formalism_L2_Col_ctl_mulVec_std
import Theorems.hex_a4.hex_76.Thm_Formalism_L2_Col_ctl_redV_mulVec
import Theorems.hex_70.hex_d5.Thm_Formalism_L2_Col_ctl_map_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (B : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) :
    ∃ γ : Sp E n ≃ₗ[E] Sp E n, γ ∈ GLint E n P ∧ (∀ x ∈ stdAt E n P, redV P (γ x) = B.1.mulVec (redV P x)) ∧
      ∀ x ∈ stdAt E n P, redV P (γ.symm x) = (B⁻¹).1.mulVec (redV P x) := by
  have hne : (1 : 𝓞 E) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  choose A0 hA0 using fun i j => Ideal.Quotient.mk_surjective
    ((B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) i j)
  let A0' : Matrix (Fin n) (Fin n) (𝓞 E) := Matrix.of A0
  have hB0 : (Ideal.Quotient.mk P.asIdeal).mapMatrix A0' = (B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) := by
    ext i j
    exact hA0 i j
  have hdet0 : A0'.det ∉ P.asIdeal := by
    intro h
    have h1 : Ideal.Quotient.mk P.asIdeal A0'.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [RingHom.map_det, hB0] at h1
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
    rw [h1] at hu
    exact not_isUnit_zero hu
  let A : Matrix (Fin n) (Fin n) E := A0'.map (algebraMap (𝓞 E) E)
  have hdA : A.det = algebraMap (𝓞 E) E A0'.det := (RingHom.map_det _ A0').symm
  have hAdet : A.det ≠ 0 := by
    rw [hdA]
    intro h
    apply hdet0
    rw [(map_eq_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mp h]
    exact P.asIdeal.zero_mem
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  have hAi : ∀ i j, IntAt P (A i j) := fun i j => ⟨A0' i j, 1, hne, by simp [A]⟩
  have hAinv : ∀ i j, IntAt P (A⁻¹ i j) := by
    intro i j
    refine ⟨Matrix.adjugate A0' i j, A0'.det, hdet0, ?_⟩
    have hadj : Matrix.adjugate A = (Matrix.adjugate A0').map (algebraMap (𝓞 E) E) :=
      (RingHom.map_adjugate _ A0').symm
    rw [← hdA, Matrix.inv_def, Matrix.smul_apply, hadj, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv,
      ← mul_assoc, mul_inv_cancel₀ hAdet, one_mul]
  let γ : Sp E n ≃ₗ[E] Sp E n := LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hu, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hu, Matrix.toLin'_one])
  have hγ : ∀ x, γ x = A.mulVec x := fun x => Matrix.toLin'_apply A x
  have hγs : ∀ x, γ.symm x = A⁻¹.mulVec x := fun x => Matrix.toLin'_apply A⁻¹ x
  have hAB : A.map (redP P) = (B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) := by
    ext i j
    simp only [A, A0', Matrix.map_apply, Matrix.of_apply]
    rw [reduction_coe]
    exact hA0 i j
  have hAinvB : A⁻¹.map (redP P) = ((B⁻¹ : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) := by
    have h1 := ctl_map_mul A A⁻¹ hAi hAinv
    rw [Matrix.mul_nonsing_inv _ hu, hAB] at h1
    have h2 : (1 : Matrix (Fin n) (Fin n) E).map (redP P) = 1 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · simpa using reduction_coe P 1
      · simpa using reduction_coe P 0
    rw [h2] at h1
    calc A⁻¹.map (redP P) = ((B⁻¹ * B : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) * A⁻¹.map (redP P) := by
          rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = _ := by rw [Units.val_mul, Matrix.mul_assoc, ← h1, Matrix.mul_one]
  refine ⟨γ, ?_, ?_, ?_⟩
  · show ∀ x, γ x ∈ stdAt E n P ↔ x ∈ stdAt E n P
    intro x
    constructor
    · intro hx
      have h := ctl_mulVec_std A⁻¹ hAinv hx
      rwa [← hγs, LinearEquiv.symm_apply_apply] at h
    · intro hx
      rw [hγ]
      exact ctl_mulVec_std A hAi hx
  · intro x hx
    rw [hγ, ctl_redV_mulVec A hAi hx, hAB]
  · intro x hx
    rw [hγs, ctl_redV_mulVec A⁻¹ hAinv hx, hAinvB]
end Formalism.L2.Col
