-- Prove2me | solution 1 for GlobalTheory.RatCount.ncard_rational_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:53.292267+00:00
-- url     : https://prove2.me/submissions/6da99403-31fd-49ff-a5d6-a713ae886a49

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow
import Theorems.hex_ff.hex_80.Thm_GlobalTheory_RatCount_exists_den_of_isCompact_tensor
import Theorems.hex_64.hex_a1.Thm_GlobalTheory_RatCount_count_matrices
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_RatCount_normInf_inv
import Theorems.hex_14.hex_72.Thm_GlobalTheory_RatCount_normInf_nonneg
import Theorems.hex_a5.hex_fc.Thm_GlobalTheory_RatCount_continuous_normInf
import Theorems.hex_29.hex_f6.Thm_GlobalTheory_RatCount_one_le_normInf
import Theorems.hex_10.hex_9f.Thm_GlobalTheory_RatCount_house_le_normInf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_Mem_VolExists_continuous_finMat
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_82.hex_80.Thm_GlobalTheory_SmoothForms_normInf_mul_le_and_le_height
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatCount
variable {D : D7}
namespace GlobalTheory.RatCount
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ (Ω : Set (GA D V)), IsCompact Ω → ∃ N : ℕ, ∀ x : GA D V, ∃ C : ℝ, ∀ u ∈ GinfC V, ∀ y : GA D V, {γ : GA D V | γ ∈ GQ V ∧ ∃ o ∈ Ω, γ * y = x * u * o}.Finite ∧ (({γ : GA D V | γ ∈ GQ V ∧ ∃ o ∈ Ω, γ * y = x * u * o}.ncard : ℕ) : ℝ) ≤ C * normInf θ V u ^ N := by
  intro D θ V hθ Ω hΩ
  have hinj : Function.Injective fun g : GA D V => (matHom V g).1 := fun g h e =>
    Subtype.ext (Units.ext e)
  rcases Nat.eq_zero_or_pos V.rank with hV | hV
  · haveI : IsEmpty (Fin V.rank) := by rw [hV]; infer_instance
    haveI : Subsingleton (GA D V) := hinj.subsingleton
    refine ⟨0, fun x => ⟨1, fun u _ y => ⟨Set.toFinite _, ?_⟩⟩⟩
    rw [pow_zero, mul_one]
    exact_mod_cast (Set.ncard_le_one (Set.toFinite _)).2 fun a _ b _ => Subsingleton.elim a b
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  obtain ⟨N, hN⟩ := count_matrices D.host.E V.rank
  refine ⟨2 * N, fun x => ?_⟩
  have hW : IsCompact ((fun p : GA D V × GA D V => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω)) :=
    (hΩ.prod hΩ).image (continuous_fst.mul continuous_snd.inv)
  obtain ⟨B, hB⟩ := (hW.image (continuous_normInf hθ V)).bddAbove
  have hc : ∀ i j, Continuous fun g : GA D V => finMat D.sp.cm.sig V.gram (x * g * x⁻¹) i j := fun i j =>
    ((GlobalTheory.Mem.VolExists.continuous_finMat (σ := D.sp.cm.sig) V.gram).comp
      ((continuous_const.mul continuous_id).mul continuous_const)).matrix_elem i j
  obtain ⟨m, hm, hden⟩ := exists_den_of_isCompact_tensor
    (isCompact_iUnion fun i => isCompact_iUnion fun j => hW.image (hc i j))
  obtain ⟨C, hC, hT⟩ := hN m hm
  set c : ℝ := normInf θ V x ^ 2 * |B| + 1 with hcd
  have hc1 : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  refine ⟨C * c ^ N, fun u hu y => ?_⟩
  have hu1 := one_le_normInf θ hV u
  obtain ⟨hT1, hT2⟩ := hT (c * normInf θ V u ^ 2) (one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hu1))
  set S := {γ : GA D V | γ ∈ GQ V ∧ ∃ o ∈ Ω, γ * y = x * u * o}
  rcases S.eq_empty_or_nonempty with hS | ⟨γ₀, hγ₀, o₀, ho₀, e₀⟩
  · rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    positivity
  have hψ : Function.Injective fun g : GA D V => (matHom V (g * γ₀⁻¹)).1 := fun g h e =>
    mul_right_cancel (hinj e)
  have hsub : (fun g : GA D V => (matHom V (g * γ₀⁻¹)).1) '' S ⊆ (fun A => A.map (incA D)) ''
      {A : Matrix (Fin V.rank) (Fin V.rank) D.host.E |
        ∀ i j, IsIntegral ℤ ((m : D.host.E) * A i j) ∧ house (A i j) ≤ c * normInf θ V u ^ 2} := by
    rintro _ ⟨γ, ⟨hγ, o, ho, e⟩, rfl⟩
    obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 (mul_mem hγ (inv_mem hγ₀)))
    have hA : (matHom V (γ * γ₀⁻¹)).1 = δ.1.map (incA D) := (congrArg Units.val hδ).symm
    have e1 : γ * γ₀⁻¹ = x * u * (o * o₀⁻¹) * u⁻¹ * x⁻¹ := by
      rw [eq_mul_inv_of_mul_eq e, eq_mul_inv_of_mul_eq e₀]; group
    have hw : o * o₀⁻¹ ∈ (fun p : GA D V × GA D V => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω) := ⟨(o, o₀), ⟨ho, ho₀⟩, rfl⟩
    refine ⟨δ.1, fun i j => ⟨hden _ (Set.mem_iUnion₂.2 ⟨i, j, _, hw, ?_⟩), ?_⟩, hA.symm⟩
    · have h0 : finHom V u = 1 := hu
      have h1 : finHom V (x * (o * o₀⁻¹) * x⁻¹) = finHom V (γ * γ₀⁻¹) := by
        rw [e1]
        simp only [map_mul, map_inv, h0, mul_one, inv_one]
      show (finHom V (x * (o * o₀⁻¹) * x⁻¹)).1 i j = _
      rw [h1]
      show Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E) ((matHom V (γ * γ₀⁻¹)).1 i j) = _
      rw [hA]
      rfl
    · refine (house_le_normInf hθ V _ _ hA i j).trans ?_
      have hmul := (GlobalTheory.SmoothForms.normInf_mul_le_and_le_height D θ V).1
      have h0 := normInf_nonneg θ V
      have hb : normInf θ V (o * o₀⁻¹) ≤ |B| := (hB ⟨_, hw, rfl⟩).trans (le_abs_self B)
      rw [e1]
      calc _ ≤ normInf θ V x * normInf θ V u * |B| * normInf θ V u * normInf θ V x := by
            refine (hmul _ _).trans (mul_le_mul ?_ (normInf_inv θ V x).le (h0 _) ?_)
            · refine (hmul _ _).trans (mul_le_mul ?_ (normInf_inv θ V u).le (h0 _) ?_)
              · exact (hmul _ _).trans (mul_le_mul (hmul _ _) hb (h0 _) (mul_nonneg (h0 _) (h0 _)))
              · have := h0 x; positivity
            · have := h0 x; positivity
        _ ≤ _ := by rw [hcd]; nlinarith [sq_nonneg (normInf θ V u)]
  have hfin := (hT1.image _).subset hsub
  refine ⟨Set.Finite.of_finite_image hfin hψ.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective S hψ, pow_mul, mul_assoc, ← mul_pow]
  refine le_trans ?_ hT2
  exact_mod_cast (Set.ncard_le_ncard hsub (hT1.image _)).trans (Set.ncard_image_le hT1)
end GlobalTheory.RatCount
