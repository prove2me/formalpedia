-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.genHalves_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:32.552999+00:00
-- url     : https://prove2.me/submissions/100524da-8467-4d0f-90f0-3653599b6e59

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_75.hex_c3.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_toHalf
import Theorems.hex_9d.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_fromHalf
import Theorems.hex_4b.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Rec_div_pow_mul_prod_pow_left
import Theorems.hex_54.hex_5c.Thm_Formalism_L2_PairingIndexBounds_Rec_inv_div_pow_mul_prod_pow_right
import Theorems.hex_73.hex_c1.Thm_Formalism_L2_PairingIndexBounds_Rec_sq_pow_mul_div_pow_eq_prod_pow
import Theorems.hex_c7.hex_3d.Thm_Formalism_L2_PairingIndexBounds_Rec_sq_pow_mul_inv_div_pow_eq_prod_pow
import Theorems.hex_59.hex_38.Thm_Formalism_L2_PairingIndexBounds_Rec_pow_mul_pow_mul_div_pow_eq
import Theorems.hex_53.hex_83.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_iff
import Theorems.hex_b6.hex_c2.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_relIndex
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c8.hex_6a.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_pow
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7e.hex_89.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_pow
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_Th1_F_TaylorWp_T_pow
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hC : ClosChar) (hA : ApproxLow) : GenHalves := by
  intro R _ _ K _ _ _ v m n _ _ I γ t π πb n₀ ι Y₀ Y hγ0 hγI ht hto hπ0 hπv hπb hcop hl0 hli h0i hi0 i
  obtain ⟨d₀, hd₀, hl₀⟩ := hl0
  obtain ⟨d₁, hd₁, hl₁⟩ := hli i
  have hP : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ0
  have hQ : algebraMap R K πb ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (fun h => hπb (h ▸ v.asIdeal.zero_mem))
  have hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s (π ^ n₀ * π ^ n₀) := fun s hs =>
    have h := (hcop s hs).pow_right (n := n₀); h.mul_right h
  obtain ⟨x, y, hxy⟩ : IsCoprime (πb ^ n₀ * πb ^ n₀) (π ^ n₀ * π ^ n₀) := by
    have h := (hcop πb hπb).pow (m := n₀) (n := n₀)
    have h' := h.mul_left h
    exact h'.mul_right h'
  have h00 : ∀ z ∈ Y₀, (π * πb) ^ n₀ • z ∈ Y₀ := fun z hz => Y₀.smul_mem _ hz
  intro u MA MB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨(x * (πb ^ n₀ * πb ^ n₀)) • w, Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ hw, ?_⟩,
      (y * (π ^ n₀ * π ^ n₀)) • w, Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ hw, ?_⟩, ?_⟩
    · exact gh_toHalf I (r := x * (π * πb) ^ n₀)
        (fun z hz => by rw [mul_smul]; exact Y₀.smul_mem x (hi0 i z hz))
        (by simp only [u, map_mul, map_pow]; exact div_pow_mul_prod_pow_left hP n₀) w hw
    · exact gh_toHalf I (r := y * (π * πb) ^ n₀)
        (fun z hz => by rw [mul_smul]; exact Y₀.smul_mem y (hi0 i z hz))
        (by simp only [u, map_mul, map_pow]; exact inv_div_pow_mul_prod_pow_right hQ n₀) w hw
    · rw [← add_smul, hxy, one_smul]
  · intro a ha b hb hab
    have hfa : (y * (π ^ n₀ * π ^ n₀)) • a ∈ I • Y i :=
      gh_fromHalf I (r := y * (π * πb) ^ n₀)
        (fun z hz => by rw [mul_smul]; exact (Y i).smul_mem y (h0i i z hz))
        (by simp only [u, map_mul, map_pow]; exact sq_pow_mul_div_pow_eq_prod_pow hP n₀) a ha
    have heb : (x * (πb ^ n₀ * πb ^ n₀)) • b ∈ I • Y i :=
      gh_fromHalf I (r := x * (π * πb) ^ n₀)
        (fun z hz => by rw [mul_smul]; exact (Y i).smul_mem x (h0i i z hz))
        (by simp only [u, map_mul, map_pow]; exact sq_pow_mul_inv_div_pow_eq_prod_pow hQ n₀) b hb
    have h1 : (x * (πb ^ n₀ * πb ^ n₀)) • (a + b) + (y * (π ^ n₀ * π ^ n₀)) • a -
        (x * (πb ^ n₀ * πb ^ n₀)) • b = (x * (πb ^ n₀ * πb ^ n₀) + y * (π ^ n₀ * π ^ n₀)) • a := by
      rw [smul_add, add_smul]; abel
    rw [hxy, one_smul] at h1
    rw [← h1]
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hab) hfa) heb
  · intro a ha
    exact gh_read_iff hC I v hγ0 hγI ht hto hcopB (Y i) hd₁ hl₁
      (gh_fromHalf I (r := (π * πb) ^ n₀) (h0i i)
        (by simp only [u, map_mul, map_pow]; exact pow_mul_pow_mul_div_pow_eq hP n₀) a ha)
  · exact gh_relIndex hC hA v I rfl hγ0 hγI ht hto hπ0 hπb hcop hxy Y₀ (Y i) Y₀ hd₁ hd₀ hl₁ hl₀
      (h0i i) (hi0 i) h00
  · exact gh_relIndex hC hA v I rfl hγ0 hγI ht hto hπ0 hπb hcop hxy Y₀ Y₀ (Y i) hd₀ hd₁ hl₀ hl₁
      h00 h00 (h0i i)
end Formalism.L2.PairingIndexBounds.Rec
