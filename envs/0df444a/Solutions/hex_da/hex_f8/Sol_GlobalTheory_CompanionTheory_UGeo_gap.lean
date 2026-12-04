-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:59.316778+00:00
-- url     : https://prove2.me/submissions/89a02ff2-557a-4962-9921-fbe17c1b9cd5

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Definitions.hex_2a.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBoundStatement
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Definitions.hex_83.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjectionsStatement
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_T_exists_gap_interval_avoiding_finite_family
import Theorems.hex_53.hex_4d.Thm_GlobalTheory_T_exists_graded_matrix_eigen_bound
import Theorems.hex_e4.hex_14.Thm_GlobalTheory_T_inverse_gram_eigenvalues_sum_hs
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Matrix
open scoped Pointwise
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution (g : S7.UJ ε) (hn : (n : ℝ) < hs (S7.toM g)) :
    ∃ (A' : Matrix (Fin n) (Fin n) ℂ) (α β : ℝ), IsGrad ε A' ∧ 1 ≤ β ∧ β ≤ α ∧
      Real.log (hs (S7.toM g) / n) / (n + 1) ≤ Real.log α - Real.log β ∧
      ∀ y : Fin n → ℂ, α * nsq (Pm A' *ᵥ y) + β⁻¹ * nsq (Pz A' *ᵥ y) ≤ nsq (S7.toM g⁻¹ *ᵥ y) := by
  have hT : ((S7.toM g⁻¹)ᴴ * S7.toM g⁻¹).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  obtain ⟨hpos, hsum⟩ := GlobalTheory.T.inverse_gram_eigenvalues_sum_hs n ε g hT
  set lam := hT.eigenvalues with hlam
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [Formalism.REAL.hs] at hn
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set h := hs (S7.toM g) with hh
  have hq : 1 < h / n := (one_lt_div hnR).2 hn
  obtain ⟨i₁, hi₁⟩ : ∃ i, h / n ≤ lam i := by
    by_contra hc
    push_neg at hc
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i (_ : i ∈ Finset.univ) => hc i
    rw [hsum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [mul_div_cancel₀ _ hnR.ne'] at this
    exact lt_irrefl _ this
  let l : Fin n → ℝ := fun i => |Real.log (lam i)|
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  set L := l i₀ with hL
  have hLlog : Real.log (h / n) ≤ L := by
    calc Real.log (h / n) ≤ Real.log (lam i₁) := Real.log_le_log (by linarith) hi₁
      _ ≤ l i₁ := le_abs_self _
      _ ≤ L := hmax _ (Finset.mem_univ _)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.log_pos hq) hLlog
  obtain ⟨r, hr, hgap⟩ := GlobalTheory.T.exists_gap_interval_avoiding_finite_family n l L hLpos (fun i => ⟨abs_nonneg _, hmax i (Finset.mem_univ _)⟩) ⟨i₀, rfl⟩
  set w := L / ((n : ℝ) + 1) with hw
  have hwpos : 0 < w := div_pos hLpos (by positivity)
  have hLw : L = ((n : ℝ) + 1) * w := by rw [hw]; field_simp
  set α := Real.exp (((r : ℝ) + 1) * w) with hα
  set β := Real.exp ((r : ℝ) * w) with hβ
  have hα1 : 1 < α := Real.one_lt_exp_iff.2 (by positivity)
  have hβ1 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hβα : β ≤ α := Real.exp_le_exp.2 (by nlinarith)
  have hαi : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  let f : ℝ → ℝ := fun s => if α ≤ s then -1 else if s ≤ α⁻¹ then 1 else 0
  have hf : ∀ s : ℝ, 0 < s → (f s = -1 ∨ f s = 0 ∨ f s = 1) ∧ f s⁻¹ = - f s := by
    intro s hsp
    have hsi : 0 < s⁻¹ := inv_pos.2 hsp
    have hαp : 0 < α := by linarith
    by_cases h1 : α ≤ s
    · have h2 : s⁻¹ ≤ α⁻¹ := inv_anti₀ hαp h1
      have h3 : ¬ α ≤ s⁻¹ := by intro h; linarith
      simp [f, h1, h2, h3]
    · by_cases h2 : s ≤ α⁻¹
      · have h3 : α ≤ s⁻¹ := by
          have := inv_anti₀ hsp h2
          rwa [inv_inv] at this
        simp [f, h1, h2, h3]
      · push_neg at h1 h2
        have h3 : ¬ α ≤ s⁻¹ := by
          intro h
          have := inv_anti₀ hαp h
          rw [inv_inv] at this
          linarith
        have h4 : ¬ s⁻¹ ≤ α⁻¹ := by
          intro h
          have := inv_anti₀ hsi h
          rw [inv_inv, inv_inv] at this
          linarith
        simp [f, not_le.2 h1, not_le.2 h2, h3, h4]
  have hzero : ∀ i, f (lam i) = 0 → l i < ((r : ℝ) + 1) * w := by
    intro i hi
    have h1 : ¬ α ≤ lam i := by
      intro h
      simp [f, h] at hi
    have h2 : ¬ lam i ≤ α⁻¹ := by
      intro h
      simp [f, h1, h] at hi
    push_neg at h1 h2
    have e1 : Real.log (lam i) < ((r : ℝ) + 1) * w := by
      have := (Real.log_lt_log_iff (hpos i) (by linarith)).2 h1
      rwa [hα, Real.log_exp] at this
    have e2 : -(((r : ℝ) + 1) * w) < Real.log (lam i) := by
      have := (Real.log_lt_log_iff (by positivity) (hpos i)).2 h2
      rwa [hα, Real.log_inv, Real.log_exp] at this
    exact abs_lt.2 ⟨e2, e1⟩
  have hneg : ∀ s, f s = -1 → α ≤ s := by
    intro s hi
    by_contra hc
    by_cases h2 : s ≤ α⁻¹
    · simp only [f, if_neg hc, if_pos h2] at hi
      norm_num at hi
    · simp only [f, if_neg hc, if_neg h2] at hi
      norm_num at hi
  obtain ⟨A', hA', hy⟩ := GlobalTheory.T.exists_graded_matrix_eigen_bound n ε g hT f α β hf
    (fun i hi => hneg _ hi)
    (fun i hi => by
      have h1 := hzero i hi
      have h2 : l i < (r : ℝ) * w := by
        rcases hgap i with h | h
        · exact h
        · linarith
      have h3 : -((r : ℝ) * w) < Real.log (lam i) := (abs_lt.1 h2).1
      have h4 : β⁻¹ = Real.exp (-((r : ℝ) * w)) := by rw [hβ, Real.exp_neg]
      rw [h4]
      calc Real.exp (-((r : ℝ) * w)) ≤ Real.exp (Real.log (lam i)) := Real.exp_le_exp.2 h3.le
        _ = lam i := Real.exp_log (hpos i))
    ⟨i₀, fun hi => by
      have h1 := hzero i₀ hi
      have h2 : ((r : ℝ) + 1) ≤ n := by exact_mod_cast hr
      have h3 : L < ((r : ℝ) + 1) * w := h1
      nlinarith⟩
  refine ⟨A', α, β, hA', hβ1, hβα, ?_, hy⟩
  rw [hα, hβ, Real.log_exp, Real.log_exp]
  have : Real.log (h / n) / ((n : ℝ) + 1) ≤ w := div_le_div_of_nonneg_right hLlog (by positivity)
  linarith
end GlobalTheory.CompanionTheory.UGeo
