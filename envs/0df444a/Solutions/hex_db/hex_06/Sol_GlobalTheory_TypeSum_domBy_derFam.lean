-- Prove2me | solution 1 for GlobalTheory.TypeSum.domBy_derFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:21.713956+00:00
-- url     : https://prove2.me/submissions/63b2f122-8f65-4c73-af7b-cff5df8d9a1d

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_7f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubLeOfDerivIcc
import Theorems.hex_89.hex_07.Thm_GlobalTheory_TypeSum_IsDerFam_hasDerivAt_exp
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_TypeSum_norm_sub_le_of_deriv_Icc
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_TypeSum_continuous_exp_smul
import Theorems.hex_d2.hex_98.Thm_GlobalTheory_TypeSum_continuous_hs
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ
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
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.TypeSum
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) (Z : Set (Mx n)) (C : ℝ) (N : ℕ) (F Φ : List (Mx n) → Mx n → ℂ)
    (g : Mx n) (hZ : IsCompact Z) (hZU : Z ⊆ UJset ε) (hC : 0 ≤ C) (hg : g ∈ UJset ε) (hF : IsDerFam ε F)
    (hG : FamGrowth ε N F) (hΦ : IsDerFam ε Φ) (h0 : DomBy ε Z C g (F []) (Φ [])) (l : List (Mx n))
    (hl : ∀ Y ∈ l, Y ∈ lieSet ε) : DomBy ε Z C g (F l) (Φ l) := by
  induction l with
  | nil => exact h0
  | cons X l ih =>
    have hX := hl X List.mem_cons_self
    have hl' := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    have ih := ih hl'
    intro ι _ a g' hg' M hM hb
    obtain ⟨C', hC'⟩ := hG (X :: X :: l) (by
      intro Y hY
      rcases List.mem_cons.1 hY with rfl | hY
      exacts [hX, hl Y hY])
    have hmem : ∀ y ∈ Z, ∀ j, g * y * g' j ∈ UJset ε := fun y hy j => mul_mem_UJ (mul_mem_UJ hg (hZU hy)) (hg' j)
    have hcont : Continuous fun p : Mx n × ℝ =>
        ∑ j, ‖a j‖ * (C' * (1 + hs (g * p.1 * g' j * NormedSpace.exp (p.2 • X))) ^ N) := by
      refine continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_const.mul
        ((continuous_const.add (continuous_hs.comp ?_)).pow _))
      exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
        ((continuous_exp_smul X).comp continuous_snd)
    obtain ⟨K₀, hK₀⟩ := (hZ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).bddAbove_image hcont.continuousOn
    set K := max K₀ 0 with hK
    have hK0 : 0 ≤ K := le_max_right _ _
    have h2 : ∀ y ∈ Z, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        ‖∑ j, a j * F (X :: X :: l) (g * y * g' j * NormedSpace.exp (s • X))‖ ≤ K := by
      intro y hy s hs'
      refine (norm_sum_le _ _).trans (le_trans ?_ ((hK₀ ⟨(y, s), ⟨hy, hs'⟩, rfl⟩).trans (le_max_left _ _)))
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC' _ (mul_mem_UJ (hmem y hy j) (exp_mem_UJ hX s))) (norm_nonneg _)
    have e0 : NormedSpace.exp ((0 : ℝ) • X) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
    have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖∑ j, a j * Φ (X :: l) (g' j)‖ ≤ C * (M + K * δ) := by
      intro δ hδ hδ1
      have h1 : ∀ y ∈ Z, ∀ s ∈ Set.Icc (-δ) δ,
          ‖∑ j, a j * F (X :: l) (g * y * g' j * NormedSpace.exp (s • X))‖ ≤ M + K * δ := by
        intro y hy s hs'
        have h := norm_sub_le_of_deriv_Icc
          (f := fun t => ∑ j, a j * F (X :: l) (g * y * g' j * NormedSpace.exp (t • X)))
          (fun s => HasDerivAt.fun_sum fun j _ => (hF.hasDerivAt_exp hl hX (hmem y hy j) s).const_mul (a j))
          zero_le_one (h2 y hy) (t := s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        simp only [e0, Matrix.mul_one] at h
        have h' : K * |s| ≤ K * δ := mul_le_mul_of_nonneg_left (abs_le.2 hs') hK0
        have := norm_le_norm_add_norm_sub' (∑ j, a j * F (X :: l) (g * y * g' j * NormedSpace.exp (s • X)))
          (∑ j, a j * F (X :: l) (g * y * g' j))
        linarith [hb y hy]
      have hψ : HasDerivAt (fun t : ℝ => ∑ j, a j * Φ l (g' j * NormedSpace.exp (t • X)))
          (∑ j, a j * Φ (X :: l) (g' j)) 0 :=
        HasDerivAt.fun_sum fun j _ => (hΦ l hl' X hX _ (hg' j)).const_mul (a j)
      have hMK : 0 ≤ M + K * δ := by positivity
      refine hψ.le_of_lip' (by positivity) ?_
      filter_upwards [Icc_mem_nhds (a := -δ) (b := δ) (x := (0 : ℝ)) (by linarith) hδ] with t ht
      have h := ih (ι ⊕ ι) (Sum.elim a fun j => -a j) (Sum.elim (fun j => g' j * NormedSpace.exp (t • X)) g')
        (by
          rintro (j | j)
          exacts [mul_mem_UJ (hg' j) (exp_mem_UJ hX t), hg' j]) ((M + K * δ) * |t|) (by positivity) (by
          intro y hy
          have h := norm_sub_le_of_deriv_Icc
            (f := fun t => ∑ j, a j * F l (g * y * g' j * NormedSpace.exp (t • X)))
            (fun s => HasDerivAt.fun_sum fun j _ => (hF.hasDerivAt_exp hl' hX (hmem y hy j) s).const_mul (a j))
            hδ.le (h1 y hy) ht
          simpa only [e0, Matrix.mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
            Finset.sum_neg_distrib, ← sub_eq_add_neg, Matrix.mul_assoc] using h)
      simpa only [e0, Matrix.mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_zero, Real.norm_eq_abs, mul_assoc] using h
    have hlim : Tendsto (fun δ : ℝ => C * (M + K * δ)) (𝓝[>] 0) (𝓝 (C * M)) := by
      have hc : Continuous fun δ : ℝ => C * (M + K * δ) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    exact key δ hδ.1 hδ.2
end GlobalTheory.TypeSum
