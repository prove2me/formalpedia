-- Prove2me | solution 1 for MainStatements.WeightKernel.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:39:20.190806+00:00
-- url     : https://prove2.me/submissions/a940065a-ecfb-4858-91d5-878c267638c3

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_6d.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PVanish
import Theorems.hex_58.hex_5b.Thm_MainStatements_WeightKernel_PVanish_contDiff_triple_matrix_product
import Theorems.hex_a6.hex_34.Thm_MainStatements_WeightKernel_PVanish_triple_product_matrix_coordinates
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements.WeightKernel.PVanish
namespace MainStatements.WeightKernel
theorem _root_.solution : KerSwap → IdentOne → IdentTwo → Vanish := by
  intro hSwap hOne hTwo H _ _ _ _ _ _ _ _ n ι hemb s B hB μ _ _ dt _ _ Ω I _ _ m _ c q hK hq hInv φ hφ hOrb
  obtain ⟨hφc, Φφ, hΦφ, hφeq⟩ := hφ
  have hmc : Continuous (matCoord ι) := hemb.continuous
  have hφcont : Continuous φ := by
    rw [show φ = fun g => Φφ (matCoord ι g) from funext hφeq]
    exact hΦφ.continuous.comp hmc
  let bp : ContDiffBump (matCoord ι s) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : H → ℝ := fun y => bp (matCoord ι y)
  have hψc : Continuous ψ := bp.continuous.comp hmc
  have hψcs : HasCompactSupport ψ := bp.hasCompactSupport.comp_isClosedEmbedding hemb
  have hψs : 0 < ψ s := by
    have : ψ s = 1 := bp.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [this]
    exact one_pos
  obtain ⟨a, ha0, ha⟩ := hOne H n ι hmc s B hB μ dt ψ hψc hψcs (fun y => bp.nonneg) hψs
  obtain ⟨Kset, hKc, hKprop⟩ := hB.proper (tsupport φ) (tsupport ψ) hφc.isCompact hψcs.isCompact
  let p : H → Mx n × Mx n := fun k => (matCoord ι k, matCoord ι k⁻¹)
  have hp : Continuous p := hmc.prodMk (hmc.comp continuous_inv)
  let W₁ : Mx n × (Mx n × Mx n) → ℂ := fun z =>
    Φφ z.1 * ((B (z.1, z.2.1) : ℝ) : ℂ) * ((bp (mul3 z.2.2 z.1 z.2.1) : ℝ) : ℂ)
  let W₂ : Mx n × (Mx n × Mx n) → ℂ := fun z =>
    Φφ (mul3 z.2.1 z.1 z.2.2) * ((B (mul3 z.2.1 z.1 z.2.2, z.2.1) : ℝ) : ℂ) * ((bp z.1 : ℝ) : ℂ)
  have hfst : ContDiff ℝ ∞ fun z : Mx n × (Mx n × Mx n) => z.1 := contDiff_fst
  have hA : ContDiff ℝ ∞ fun z : Mx n × (Mx n × Mx n) => z.2.1 := contDiff_fst.comp contDiff_snd
  have hC : ContDiff ℝ ∞ fun z : Mx n × (Mx n × Mx n) => z.2.2 := contDiff_snd.comp contDiff_snd
  have hM1 := contDiff_triple_matrix_product hC hfst hA
  have hM2 := contDiff_triple_matrix_product hA hfst hC
  have hW₁ : ContDiff ℝ ∞ W₁ :=
    ((hΦφ.comp hfst).mul (Complex.ofRealCLM.contDiff.comp (hB.smooth.comp (hfst.prodMk hA)))).mul
      (Complex.ofRealCLM.contDiff.comp (bp.contDiff.comp hM1))
  have hW₂ : ContDiff ℝ ∞ W₂ :=
    ((hΦφ.comp hM2).mul (Complex.ofRealCLM.contDiff.comp (hB.smooth.comp (hM2.prodMk hA)))).mul
      (Complex.ofRealCLM.contDiff.comp (bp.contDiff.comp hfst))
  have hW₁pt : ∀ y k : H, W₁ (matCoord ι y, p k) =
      φ y * ((B (matCoord ι y, matCoord ι k) : ℂ) * (ψ (k⁻¹ * y * k) : ℂ)) := by
    intro y k
    simp only [W₁, p, ψ]
    rw [triple_product_matrix_coordinates, hφeq, mul_assoc]
  have hW₂pt : ∀ y k : H, W₂ (matCoord ι y, p k) =
      φ (k * y * k⁻¹) * (B (matCoord ι (k * y * k⁻¹), matCoord ι k) : ℂ) * (ψ y : ℂ) := by
    intro y k
    simp only [W₂, p, ψ]
    rw [triple_product_matrix_coordinates, hφeq]
  have hvan1 : ∀ z k : H, k ∉ Kset → W₁ (matCoord ι (z⁻¹ * s * z), p k) = 0 := by
    intro z k hk
    rw [hW₁pt]
    by_contra hne
    apply hk
    have h1 : φ (z⁻¹ * s * z) ≠ 0 := left_ne_zero_of_mul hne
    have h23 := right_ne_zero_of_mul hne
    have h2 : (B (matCoord ι (z⁻¹ * s * z), matCoord ι k) : ℂ) ≠ 0 := left_ne_zero_of_mul h23
    have h3 : (ψ (k⁻¹ * (z⁻¹ * s * z) * k) : ℂ) ≠ 0 := right_ne_zero_of_mul h23
    have e : (z * k)⁻¹ * s * (z * k) = k⁻¹ * (z⁻¹ * s * z) * k := by group
    refine hKprop z k (subset_tsupport _ h1) ?_ (fun h0 => h2 (by simp [h0]))
    rw [e]
    exact subset_tsupport _ (Function.mem_support.2 (fun h0 => h3 (by simp [h0])))
  have hvan2 : ∀ w k : H, k ∉ Kset → W₂ (matCoord ι (w⁻¹ * s * w), p k) = 0 := by
    intro w k hk
    rw [hW₂pt]
    by_contra hne
    apply hk
    have h12 := left_ne_zero_of_mul hne
    have h3 : (ψ (w⁻¹ * s * w) : ℂ) ≠ 0 := right_ne_zero_of_mul hne
    have h1 : φ (k * (w⁻¹ * s * w) * k⁻¹) ≠ 0 := left_ne_zero_of_mul h12
    have h2 : (B (matCoord ι (k * (w⁻¹ * s * w) * k⁻¹), matCoord ι k) : ℂ) ≠ 0 :=
      right_ne_zero_of_mul h12
    have e1 : (w * k⁻¹)⁻¹ * s * (w * k⁻¹) = k * (w⁻¹ * s * w) * k⁻¹ := by group
    have e2 : (w * k⁻¹ * k)⁻¹ * s * (w * k⁻¹ * k) = w⁻¹ * s * w := by group
    refine hKprop (w * k⁻¹) k ?_ ?_ ?_
    · rw [e1]
      exact subset_tsupport _ h1
    · rw [e2]
      exact subset_tsupport _ (Function.mem_support.2 (fun h0 => h3 (by simp [h0])))
    · rw [e1]
      exact fun h0 => h2 (by simp [h0])
  have h1 := hSwap H n ι hemb μ Ω I m c q hK (Mx n × Mx n) W₁ p Kset (tsupport φ) hW₁ hp hKc
    hφc.isCompact (by
      intro k _ y hy
      have : φ y = 0 := by
        by_contra h0
        exact hy (subset_tsupport _ h0)
      rw [hW₁pt, this, zero_mul])
  have h2 := hSwap H n ι hemb μ Ω I m c q hK (Mx n × Mx n) W₂ p Kset (tsupport ψ) hW₂ hp hKc
    hψcs.isCompact (by
      intro k _ y hy
      have : ψ y = 0 := by
        by_contra h0
        exact hy (subset_tsupport _ h0)
      rw [hW₂pt, this]
      simp)
  have hR1 : ∫ x, ker c q (fun y => ∫ k in Kset, W₁ (matCoord ι y, p k) ∂μ) x ∂m =
      a * ∫ x, ker c q φ x ∂m := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [MainStatements.WeightKernel.ker]
    rw [← tsum_mul_left]
    congr 1
    funext i
    obtain ⟨z, hz⟩ := hq i x
    rw [hz, setIntegral_eq_integral_of_forall_compl_eq_zero (hvan1 z)]
    simp only [hW₁pt]
    rw [integral_const_mul, ha z]
    ring
  have hstep : ∀ k : H, ∫ x, ker c q (fun y => W₁ (matCoord ι y, p k)) x ∂m =
      ∫ x, ker c q (fun y => W₂ (matCoord ι y, p k)) x ∂m := by
    intro k
    have hmem : (fun y => W₂ (matCoord ι y, p k)) ∈ CcMat ι := by
      refine ⟨?_, fun Y => W₂ (Y, p k), hW₂.comp (contDiff_id.prodMk contDiff_const), fun g => rfl⟩
      refine hψcs.mono ?_
      intro y hy
      rw [Function.mem_support] at hy ⊢
      intro h0
      apply hy
      rw [hW₂pt, h0]
      simp
    have hfun : (fun y => W₁ (matCoord ι y, p k)) =
        fun y => W₂ (matCoord ι (k⁻¹ * y * k⁻¹⁻¹), p k) := by
      funext y
      rw [hW₂pt, hW₁pt]
      have e : k * (k⁻¹ * y * k⁻¹⁻¹) * k⁻¹ = y := by group
      rw [e, inv_inv]
      ring
    rw [hfun]
    exact hInv _ hmem k⁻¹
  have hR2 : ∫ x, ker c q (fun y => ∫ k in Kset, W₂ (matCoord ι y, p k) ∂μ) x ∂m = 0 := by
    have hz : ∀ x, ker c q (fun y => ∫ k in Kset, W₂ (matCoord ι y, p k) ∂μ) x = 0 := by
      intro x
      simp only [MainStatements.WeightKernel.ker]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      obtain ⟨w, hw⟩ := hq i x
      rw [hw, setIntegral_eq_integral_of_forall_compl_eq_zero (hvan2 w)]
      simp only [hW₂pt]
      rw [integral_mul_const, hTwo H n ι hmc s B hB μ dt φ hφcont hφc hOrb w]
      simp
    simp [hz]
  have key : a * ∫ x, ker c q φ x ∂m = 0 := by
    rw [← hR1, ← h1]
    simp only [hstep]
    rw [h2]
    exact hR2
  exact (mul_eq_zero.1 key).resolve_left ha0
end MainStatements.WeightKernel
