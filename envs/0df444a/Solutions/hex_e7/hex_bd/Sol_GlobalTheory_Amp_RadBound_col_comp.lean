-- Prove2me | solution 1 for GlobalTheory.Amp.RadBound.col_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:38:45.682255+00:00
-- url     : https://prove2.me/submissions/3367e905-529b-43b2-bf18-6cf536b0aede

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RadicalCoordinatesBoundedMajorantLengths
import Theorems.hex_d3.hex_b1.Thm_GlobalTheory_Amp_RadBound_diag_inv
import Theorems.hex_22.hex_14.Thm_GlobalTheory_Amp_RadBound_mE_e
import Theorems.hex_d6.hex_7e.Thm_GlobalTheory_Amp_RadBound_middleSpaceLeviEmbedding_mulVec_dual_isotropic_coord
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_Amp_RadBound_mE_w
import Theorems.hex_1b.hex_26.Thm_GlobalTheory_Amp_RadBound_uE_e
import Theorems.hex_aa.hex_99.Thm_GlobalTheory_Amp_RadBound_isotropicLeviEmbedding_mulVec_dual_isotropic_coord
import Theorems.hex_f8.hex_d8.Thm_GlobalTheory_Amp_RadBound_uE_w
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Amp_GramFlag_eucl_eq
import Theorems.hex_5e.hex_77.Thm_GlobalTheory_Amp_Rad_herm_neg_left
import Theorems.hex_ec.hex_99.Thm_GlobalTheory_Amp_Rad_herm_neg_right
import Theorems.hex_f3.hex_a7.Thm_GlobalTheory_Amp_Rad_mEmb_inv
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_89.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_inv
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Amp_UEmb_uEmb_inv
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadBound
open GlobalTheory.Amp.GramFlag (eucl_eq)
variable {k r : ℕ}
open GlobalTheory.Amp.Rad
namespace GlobalTheory.Amp.RadBound
theorem _root_.solution (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hm : m ∈ UH (Hb k)) (d : Fin r) :
    (∀ c, ((pEl k r B S * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)⁻¹ *ᵥ bvec (esI k r d))
      (esI k r c) = if c = d then (a c : ℂ) else 0) ∧
    (∀ j, ((pEl k r B S * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)⁻¹ *ᵥ bvec (esI k r d))
      (wI k r j) = -(m⁻¹ *ᵥ B d) j) ∧
    (∀ c, ((pEl k r B S * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)⁻¹ *ᵥ bvec (esI k r d))
      (eI k r c) = (a c : ℂ)⁻¹ * (-S c d - herm (Hb k) (B d) (B c) / 2)) := by
  have ha0 : ∀ b, (a b : ℂ) ≠ 0 := fun b => by exact_mod_cast (ha b).ne'
  have hD : IsUnit (Matrix.diagonal fun b => (a b : ℂ)).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => ha0 b)
  have hinv : (pEl k r B S * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)⁻¹ =
      mEmb k r m⁻¹ * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)⁻¹) * pEl k r (-B) (-S)) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mEmb_inv m hm, UEmb.uEmb_inv _ hD, pEl_inv,
      diag_inv _ ha0]
  have hv : ∀ x, (pEl k r (-B) (-S) *ᵥ bvec (esI k r d)) x = pEl k r (-B) (-S) x (esI k r d) :=
    fun x => mulVec_bvec _ _ _
  have hDi : (Matrix.diagonal fun b => (a b : ℂ)⁻¹)⁻¹ = Matrix.diagonal fun b => (a b : ℂ) := by
    rw [diag_inv _ (fun b => inv_ne_zero (ha0 b))]
    simp
  rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨fun c => ?_, fun j => ?_, fun c => ?_⟩
  · rw [middleSpaceLeviEmbedding_mulVec_dual_isotropic_coord, isotropicLeviEmbedding_mulVec_dual_isotropic_coord, hDi]
    simp [Matrix.diagonal_apply, hv, pEl_ss]
    by_cases h : c = d
    · subst h
      simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  · rw [mE_w]
    have e : (fun i => (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)⁻¹) *ᵥ
        (pEl k r (-B) (-S) *ᵥ bvec (esI k r d))) (wI k r i)) = -B d := by
      funext i
      rw [uE_w, hv, pEl_ws]
      rfl
    rw [e, Matrix.mulVec_neg]
    rfl
  · rw [mE_e, uE_e]
    simp [Matrix.diagonal_apply, hv, pEl_es, herm_neg_left, herm_neg_right]
end GlobalTheory.Amp.RadBound
