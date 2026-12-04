-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.frameFix_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:14:29.40091+00:00
-- url     : https://prove2.me/submissions/e0948f21-829b-4606-bd2b-bee2e5cd4fa1

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_cd.hex_5d.Thm_Formalism_L2_SG_Pf_WFL_HNL_uMat_mul_inv
import Theorems.hex_b8.hex_31.Thm_Formalism_L2_SG_Pf_WFL_HNL_uMat_inv_mul
import Theorems.hex_07.hex_0e.Thm_Formalism_L2_SG_Pf_WFL_HNL_continuous_uMat
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ac.hex_26.Thm_Formalism_L2_SG_Pf_WFL_Qm_mul_Qi
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_SG_WuDecayPf_continuous_uMat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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


section
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
private theorem hJ_mulVec_of_inUJ {H : Matrix (Fin n) (Fin n) ℂ} (hH : Formalism.REAL.inUJ ε H) (x y : Fin n → ℂ) :
    hJ ε (H *ᵥ x) (H *ᵥ y) = hJ ε x y := by
  have hH' : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε := hH
  unfold hJ
  conv_rhs => rw [← hH']
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
end Formalism.L2.SG.Pf.WFL.HNL
namespace Formalism.L2.SG.Pf.WFL
open Formalism.L2.SG.Pf.WFL.HNL
variable {k r : ℕ}
private theorem hJ_swap_eq_star {n : ℕ} (ε : Fin n → Bool) (x y : Fin n → ℂ) :
    hJ ε y x = star (hJ ε x y) := by
  simp only [hJ, Formalism.REAL.Jm, Matrix.mulVec_diagonal, dotProduct, star_sum, star_mul', star_star,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [star_one, star_neg] <;> ring
private theorem hJ_add_right' {n : ℕ} (ε : Fin n → Bool) (x y y' : Fin n → ℂ) :
    hJ ε x (y + y') = hJ ε x y + hJ ε x y' := by
  simp only [hJ, Matrix.mulVec_add, dotProduct_add]
private theorem hJ_smul_right_unitary_haar_products {n : ℕ} (ε : Fin n → Bool) (x y : Fin n → ℂ) (c : ℂ) :
    hJ ε x (c • y) = c * hJ ε x y := by
  simp only [hJ, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
private theorem hJ_sub_right_unitary_haar_products {n : ℕ} (ε : Fin n → Bool) (x y y' : Fin n → ℂ) :
    hJ ε x (y - y') = hJ ε x y - hJ ε x y' := by
  simp only [hJ, Matrix.mulVec_sub, dotProduct_sub]
private theorem hJ_right_sum {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℂ) {ι : Type} (s : Finset ι)
    (v : ι → Fin n → ℂ) : hJ ε x (∑ i ∈ s, v i) = ∑ i ∈ s, hJ ε x (v i) :=
  map_sum (AddMonoidHom.mk' (hJ ε x) (hJ_add_right' ε x)) v s
private theorem colQ_eq_frame_vector (e f : Fin r → Fin (2 * r + k + 1) → ℂ) (wf : Fin k → Fin (2 * r + k + 1) → ℂ)
    (z0 : Fin (2 * r + k + 1) → ℂ) (j : Fin (2 * r + k + 1)) :
    (∃ a, colQ e f wf z0 j = e a) ∨ (∃ a, colQ e f wf z0 j = f a) ∨ (∃ b, colQ e f wf z0 j = wf b) ∨
      colQ e f wf z0 j = z0 := by
  unfold colQ
  split_ifs <;> simp
private theorem eq_zero_of_hJ_frame_eq_zero_of_isFrameJ {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0)
    {y : Fin (2 * r + k + 1) → ℂ} (he : ∀ a, hJ ε (e a) y = 0) (hf : ∀ a, hJ ε (f a) y = 0)
    (hw : ∀ b, hJ ε (wf b) y = 0) (hz : hJ ε z0 y = 0) : y = 0 := by
  have hcol : ∀ j, hJ ε (colQ e f wf z0 j) y = 0 := fun j => by
    rcases colQ_eq_frame_vector e f wf z0 j with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨b, hb⟩ | h0
    · rw [ha]; exact he a
    · rw [ha]; exact hf a
    · rw [hb]; exact hw b
    · rw [h0]; exact hz
  have hv : (Qm e f wf z0)ᴴ *ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0 := by
    funext j
    calc ((Qm e f wf z0)ᴴ *ᵥ (Formalism.REAL.Jm ε *ᵥ y)) j = hJ ε (colQ e f wf z0 j) y := by
          simp only [Qm, hJ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
            Pi.star_apply]
      _ = 0 := hcol j
  have h1 : Qm e f wf z0 * Qi ε e f wf z0 = 1 := Qm_mul_Qi hF
  unfold Qi at h1
  calc y = (Qm e f wf z0 * (Formalism.QuantumDeterminants.Hpk k r * (Qm e f wf z0)ᴴ * Formalism.REAL.Jm ε)) *ᵥ y := by
        rw [h1, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.mul_assoc (Formalism.QuantumDeterminants.Hpk k r), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
private theorem eq_frame_expansion_of_isFrameJ {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0)
    (x : Fin (2 * r + k + 1) → ℂ) :
    x = ∑ a, hJ ε (f a) x • e a + ∑ a, hJ ε (e a) x • f a - hJ ε z0 x • z0 +
      ∑ b, hJ ε (wf b) x • wf b := by
  obtain ⟨ee, ff, ef, ez, fz, zz, ww, ew, fw, zw⟩ := hF
  have hfe : ∀ c a, hJ ε (f c) (e a) = if c = a then 1 else 0 := fun c a => by
    rw [hJ_swap_eq_star, ef]
    by_cases h : a = c
    · subst h; simp
    · simp [h, Ne.symm h]
  have hze : ∀ a, hJ ε z0 (e a) = 0 := fun a => by rw [hJ_swap_eq_star, ez]; simp
  have hzf : ∀ a, hJ ε z0 (f a) = 0 := fun a => by rw [hJ_swap_eq_star, fz]; simp
  have hwe : ∀ b a, hJ ε (wf b) (e a) = 0 := fun b a => by rw [hJ_swap_eq_star, ew]; simp
  have hwf : ∀ b a, hJ ε (wf b) (f a) = 0 := fun b a => by rw [hJ_swap_eq_star, fw]; simp
  have hwz : ∀ b, hJ ε (wf b) z0 = 0 := fun b => by rw [hJ_swap_eq_star, zw]; simp
  have key := eq_zero_of_hJ_frame_eq_zero_of_isFrameJ ⟨ee, ff, ef, ez, fz, zz, ww, ew, fw, zw⟩
    (y := x - (∑ a, hJ ε (f a) x • e a + ∑ a, hJ ε (e a) x • f a - hJ ε z0 x • z0 +
      ∑ b, hJ ε (wf b) x • wf b))
    (fun c => by simp [hJ_sub_right_unitary_haar_products, hJ_add_right', hJ_right_sum, hJ_smul_right_unitary_haar_products, ee, ef, ez, ew])
    (fun c => by simp [hJ_sub_right_unitary_haar_products, hJ_add_right', hJ_right_sum, hJ_smul_right_unitary_haar_products, hfe, ff, fz, fw])
    (fun c => by simp [hJ_sub_right_unitary_haar_products, hJ_add_right', hJ_right_sum, hJ_smul_right_unitary_haar_products, hwe, hwf, hwz, ww])
    (by simp [hJ_sub_right_unitary_haar_products, hJ_add_right', hJ_right_sum, hJ_smul_right_unitary_haar_products, hze, hzf, zz, zw])
  exact sub_eq_zero.mp key
private theorem hJ_self_eq_frame_parseval {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0)
    (x : Fin (2 * r + k + 1) → ℂ) :
    hJ ε x x = ∑ a, (hJ ε (f a) x * star (hJ ε (e a) x) + hJ ε (e a) x * star (hJ ε (f a) x)) -
      hJ ε z0 x * star (hJ ε z0 x) + ∑ b, hJ ε (wf b) x * star (hJ ε (wf b) x) := by
  have hs : ∀ v, hJ ε x v = star (hJ ε v x) := fun v => hJ_swap_eq_star ε v x
  rw [congrArg (hJ ε x) (eq_frame_expansion_of_isFrameJ hF x)]
  simp only [hJ_sub_right_unitary_haar_products, hJ_add_right', hJ_right_sum, hJ_smul_right_unitary_haar_products]
  simp only [hs]
  rw [Finset.sum_add_distrib]
private theorem norm_mulVec_apply_le_frame_bound {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0)
    {G : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hG : Formalism.REAL.inUJ ε G) (he : ∀ a, G *ᵥ e a = e a)
    (hf : ∀ a, G *ᵥ f a = f a) (hz0 : G *ᵥ z0 = z0) (x : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    ‖(G *ᵥ x) i‖ ≤ (∑ a, ‖hJ ε (f a) x‖ + ∑ a, ‖hJ ε (e a) x‖ + ‖hJ ε z0 x‖ +
      Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x))) *
      (∑ a, ‖e a i‖ + ∑ a, ‖f a i‖ + ‖z0 i‖ + ∑ b, ‖wf b i‖) := by
  have hinv : ∀ v, G *ᵥ v = v → hJ ε v (G *ᵥ x) = hJ ε v x := fun v hv => by
    have h := HNL.hJ_mulVec_of_inUJ hG v x
    rwa [hv] at h
  have hW : (∑ b, hJ ε (wf b) (G *ᵥ x) * star (hJ ε (wf b) (G *ᵥ x))) =
      ∑ b, hJ ε (wf b) x * star (hJ ε (wf b) x) := by
    have h1 := hJ_self_eq_frame_parseval hF (G *ᵥ x)
    have h2 := hJ_self_eq_frame_parseval hF x
    rw [HNL.hJ_mulVec_of_inUJ hG] at h1
    simp only [hinv _ (he _), hinv _ (hf _), hinv _ hz0] at h1
    rw [h2] at h1
    exact (add_left_cancel h1).symm
  have hWr : (∑ b, Complex.normSq (hJ ε (wf b) (G *ᵥ x))) = ∑ b, Complex.normSq (hJ ε (wf b) x) := by
    rw [Complex.star_def] at hW
    simp only [Complex.mul_conj] at hW
    exact_mod_cast hW
  have n1 : 0 ≤ ∑ a, ‖hJ ε (f a) x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have n2 : 0 ≤ ∑ a, ‖hJ ε (e a) x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have n3 : 0 ≤ ‖hJ ε z0 x‖ := norm_nonneg _
  have n4 : 0 ≤ Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := Real.sqrt_nonneg _
  have hcf : ∀ a, ‖hJ ε (f a) (G *ᵥ x)‖ ≤ ∑ a, ‖hJ ε (f a) x‖ + ∑ a, ‖hJ ε (e a) x‖ + ‖hJ ε z0 x‖ +
      Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := fun a => by
    rw [hinv _ (hf a)]
    have := Finset.single_le_sum (fun a _ => norm_nonneg (hJ ε (f a) x)) (Finset.mem_univ a)
    linarith
  have hce : ∀ a, ‖hJ ε (e a) (G *ᵥ x)‖ ≤ ∑ a, ‖hJ ε (f a) x‖ + ∑ a, ‖hJ ε (e a) x‖ + ‖hJ ε z0 x‖ +
      Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := fun a => by
    rw [hinv _ (he a)]
    have := Finset.single_le_sum (fun a _ => norm_nonneg (hJ ε (e a) x)) (Finset.mem_univ a)
    linarith
  have hcz : ‖hJ ε z0 (G *ᵥ x)‖ ≤ ∑ a, ‖hJ ε (f a) x‖ + ∑ a, ‖hJ ε (e a) x‖ + ‖hJ ε z0 x‖ +
      Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := by
    rw [hinv _ hz0]
    linarith
  have hcw : ∀ b, ‖hJ ε (wf b) (G *ᵥ x)‖ ≤ ∑ a, ‖hJ ε (f a) x‖ + ∑ a, ‖hJ ε (e a) x‖ + ‖hJ ε z0 x‖ +
      Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := fun b => by
    have h1 : ‖hJ ε (wf b) (G *ᵥ x)‖ ≤ Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) x)) := by
      rw [← hWr]
      calc ‖hJ ε (wf b) (G *ᵥ x)‖ = Real.sqrt (‖hJ ε (wf b) (G *ᵥ x)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (Complex.normSq (hJ ε (wf b) (G *ᵥ x))) := by rw [Complex.normSq_eq_norm_sq]
        _ ≤ _ := Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (hJ ε (wf b) (G *ᵥ x)))
              (Finset.mem_univ b))
    linarith
  have hd := congrFun (eq_frame_expansion_of_isFrameJ hF (G *ᵥ x)) i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd
  rw [hd]
  have h4 : ∀ p q s t : ℂ, ‖p + q - s + t‖ ≤ ‖p‖ + ‖q‖ + ‖s‖ + ‖t‖ := fun p q s t =>
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine (h4 _ _ _ _).trans ?_
  rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcf a) (norm_nonneg (e a i))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hce a) (norm_nonneg (f a i))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcz (norm_nonneg (z0 i))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcw b) (norm_nonneg (wf b i))
private theorem exists_entry_bound_of_fixes_frame {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0) :
    ∃ C : ℝ, ∀ G : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Formalism.REAL.inUJ ε G →
      (∀ a, G *ᵥ e a = e a) → (∀ a, G *ᵥ f a = f a) → G *ᵥ z0 = z0 → ∀ i j, ‖G i j‖ ≤ C := by
  refine ⟨∑ j, ∑ i, (∑ a, ‖hJ ε (f a) (Pi.single j 1)‖ + ∑ a, ‖hJ ε (e a) (Pi.single j 1)‖ +
      ‖hJ ε z0 (Pi.single j 1)‖ + Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) (Pi.single j 1)))) *
      (∑ a, ‖e a i‖ + ∑ a, ‖f a i‖ + ‖z0 i‖ + ∑ b, ‖wf b i‖), fun G hG he hf hz0 i j => ?_⟩
  have h := norm_mulVec_apply_le_frame_bound hF hG he hf hz0 (Pi.single j 1) i
  rw [Matrix.mulVec_single_one] at h
  change ‖G i j‖ ≤ _ at h
  have key : ∀ T : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℝ, (∀ j' i', 0 ≤ T j' i') →
      T j i ≤ ∑ j', ∑ i', T j' i' := fun T hT =>
    (Finset.single_le_sum (f := fun i' => T j i') (fun i' _ => hT j i') (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j' => ∑ i', T j' i') (fun j' _ => Finset.sum_nonneg fun i' _ => hT j' i')
        (Finset.mem_univ j))
  refine h.trans (key (fun j' i' => (∑ a, ‖hJ ε (f a) (Pi.single j' 1)‖ + ∑ a, ‖hJ ε (e a) (Pi.single j' 1)‖ +
      ‖hJ ε z0 (Pi.single j' 1)‖ + Real.sqrt (∑ b, Complex.normSq (hJ ε (wf b) (Pi.single j' 1)))) *
      (∑ a, ‖e a i'‖ + ∑ a, ‖f a i'‖ + ‖z0 i'‖ + ∑ b, ‖wf b i'‖)) fun j' i' => ?_)
  positivity
end Formalism.L2.SG.Pf.WFL
end
end

set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
open Formalism.L2.SG.Pf.WFL.HNL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 z : Fin (2 * r + k + 1) → ℂ} {c : ℂ}
    (hF : IsFrameJ ε e f wf z0) (hz : z0 = c • z) :
    IsCompact {g : Formalism.REAL.UJ ε | (∀ a, uMat g *ᵥ e a = e a) ∧ (∀ a, uMat g *ᵥ f a = f a) ∧
      uMat g *ᵥ z = z} := by
  obtain ⟨C, hC⟩ := exists_entry_bound_of_fixes_frame hF
  have hfixz : ∀ G : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, G *ᵥ z = z → G *ᵥ z0 = z0 :=
    fun G h => by rw [hz, Matrix.mulVec_smul, h]
  have hinvfix : ∀ (g : Formalism.REAL.UJ ε) (v : Fin (2 * r + k + 1) → ℂ), uMat g *ᵥ v = v → uMat g⁻¹ *ᵥ v = v :=
    fun g v h => by
      conv_lhs => rw [← h]
      rw [Matrix.mulVec_mulVec, uMat_inv_mul, Matrix.one_mulVec]
  have hclosed : IsClosed {g : Formalism.REAL.UJ ε | (∀ a, uMat g *ᵥ e a = e a) ∧ (∀ a, uMat g *ᵥ f a = f a) ∧
      uMat g *ᵥ z = z} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    refine (isClosed_iInter fun a => ?_).inter ((isClosed_iInter fun a => ?_).inter ?_) <;>
      exact isClosed_eq (continuous_uMat.matrix_mulVec continuous_const) continuous_const
  have hB : IsCompact {A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ | ∀ i j, ‖A i j‖ ≤ C} := by
    have h := isCompact_univ_pi fun (_ : Fin (2 * r + k + 1)) => isCompact_univ_pi fun (_ : Fin (2 * r + k + 1)) =>
      isCompact_closedBall (0 : ℂ) C
    have heq : {A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ | ∀ i j, ‖A i j‖ ≤ C} =
        Set.univ.pi fun (_ : Fin (2 * r + k + 1)) => Set.univ.pi fun (_ : Fin (2 * r + k + 1)) => Metric.closedBall (0 : ℂ) C := by
      refine Set.ext fun A => ⟨fun hA => Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_,
        fun hA i j => ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hA i j
      · have h' := Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hA i) j
        simpa [Metric.mem_closedBall, dist_zero_right] using h'
    rw [heq]
    exact h
  have hTc : IsClosed {p : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ |
      p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 ∧ Formalism.REAL.inUJ ε p.1} :=
    (isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const).inter
      ((isClosed_eq (continuous_snd.matrix_mul continuous_fst) continuous_const).inter
        (isClosed_eq ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          continuous_fst) continuous_const))
  have hK := (hB.prod hB).inter_right hTc
  haveI := isCompact_iff_compactSpace.mp hK
  let ψ : ↥({A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ | ∀ i j, ‖A i j‖ ≤ C} ×ˢ
      {A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ | ∀ i j, ‖A i j‖ ≤ C} ∩
      {p : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ |
        p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 ∧ Formalism.REAL.inUJ ε p.1}) → Formalism.REAL.UJ ε :=
    fun q => ⟨⟨q.1.1, q.1.2, q.2.2.1, q.2.2.2.1⟩, q.2.2.2.2⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  refine (isCompact_range hψ).of_isClosed_subset hclosed ?_
  rintro g ⟨he, hf, hzz⟩
  refine ⟨⟨(uMat g, uMat g⁻¹), ⟨⟨?_, ?_⟩, uMat_mul_inv g, uMat_inv_mul g, g.2⟩⟩, ?_⟩
  · exact hC _ g.2 he hf (hfixz _ hzz)
  · exact hC _ (g⁻¹).2 (fun a => hinvfix g _ (he a)) (fun a => hinvfix g _ (hf a))
      (hfixz _ (hinvfix g _ hzz))
  · exact Subtype.ext (Units.ext rfl)
end Formalism.L2.SG.Pf.WFL
