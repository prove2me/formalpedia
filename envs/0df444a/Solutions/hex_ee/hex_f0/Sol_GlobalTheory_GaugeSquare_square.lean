-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:59:00.425956+00:00
-- url     : https://prove2.me/submissions/87dc74ce-2c0e-495e-b2af-4e2d004797a1

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_c0.hex_79.Thm_GlobalTheory_GaugeSquare_leftInv
import Theorems.hex_45.hex_f3.Thm_GlobalTheory_GaugeSquare_lrAct_lrAct
import Theorems.hex_a5.hex_f6.Thm_GlobalTheory_GaugeSquare_lrAct_one
import Theorems.hex_2e.hex_06.Thm_GlobalTheory_GaugeSquare_exists_gamma
import Theorems.hex_fa.hex_b6.Thm_GlobalTheory_GaugeSquare_mt_inj
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_GaugeSquare_smul_lrAct
import Theorems.hex_6d.hex_f8.Thm_GlobalTheory_GaugeSquare_ratTup_lrAct
import Theorems.hex_b2.hex_9d.Thm_GlobalTheory_GaugeSquare_cancel_mat
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_GaugeSquare_emb_rel
import Theorems.hex_e9.hex_f8.Thm_GlobalTheory_GaugeSquare_emb_fix
import Theorems.hex_8a.hex_e9.Thm_GlobalTheory_GaugeSquare_emb_surj
import Theorems.hex_99.hex_28.Thm_GlobalTheory_GaugeSquare_meas_avg
import Theorems.hex_8a.hex_1d.Thm_GlobalTheory_GaugeSquare_unfold_two
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_FrameStep_frameStep
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_GaugeEx_FibProp_lrAct_one
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_GaugeEx_SwapLoc_ratTup_lrAct
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_10.hex_2f.Thm_GlobalTheory_OrbitSection_measurableSet_orbit_and_exists_section
import Theorems.hex_bc.hex_71.Thm_GlobalTheory_T_adelicTwoStepMeasure_orthogonalBases_plane_compare
import Theorems.hex_45.hex_53.Thm_GlobalTheory_T_existsUnique_stdHermitianFibreProduct_of_rank_ge_three
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_T_existsUnique_unitaryTwoStepPairMeasure
import Theorems.hex_e7.hex_71.Thm_GlobalTheory_T_stdHermitianFibreMeasure_invariant_orbit_finite_nonzero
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
namespace GlobalTheory.GaugeSquare
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ) (J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E) (x₁ x₂ : Fin 1 → Fin (M + 1 + 1) → E) (a₁ a₂ : F) (B₁ B₂ : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E) (J₁ J₂ : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (y₁ y₂ : Fin 1 → Fin (M + 1) → E) (b₁ b₂ : F) (C₁ C₂ : Matrix (Fin (M + 1)) (Fin M) E) (J₀ : Matrix (Fin M) (Fin M) E) (μ₀ : Measure (HA (AF F) σ J₀)) (μ₁ : Measure (HA (AF F) σ J₁)) (μ₂ : Measure (HA (AF F) σ J₂)) (τ₁ τ₂ : Measure (HA (AF F) σ J)), 2 ≤ M → StepData σ J x₁ a₁ B₁ J₁ → StepData σ J₁ y₁ b₁ C₁ J₀ → StepData σ J x₂ a₂ B₂ J₂ → StepData σ J₂ y₂ b₂ C₂ J₀ → B₁ * C₁ = B₂ * C₂ → μ₀.IsHaarMeasure → StepRel s σ J₁ y₁ b₁ C₁ J₀ μ₁ μ₀ → StepRel s σ J x₁ a₁ B₁ J₁ τ₁ μ₁ → StepRel s σ J₂ y₂ b₂ C₂ J₀ μ₂ μ₀ → StepRel s σ J x₂ a₂ B₂ J₂ τ₂ μ₂ → τ₁ = τ₂ := by
  intro F E _ _ _ _ _ σ hσ d b s M J x₁ x₂ a₁ a₂ B₁ B₂ J₁ J₂ y₁ y₂ b₁ b₂ C₁ C₂ J₀ μ₀ μ₁ μ₂ τ₁ τ₂ hM
    h₁ h₁' h₂ h₂' hBC hμ r₁' r₁ r₂' r₂
  obtain ⟨d₁, ⟨e₁, he₁, -⟩, c₁⟩ := GlobalTheory.FrameStep.frameStep F E σ hσ (AF F) _ J x₁ a₁ B₁ J₁ h₁
  obtain ⟨d₁', ⟨e₁', he₁', -⟩, c₁'⟩ := GlobalTheory.FrameStep.frameStep F E σ hσ (AF F) _ J₁ y₁ b₁ C₁ J₀ h₁'
  obtain ⟨d₂, ⟨e₂, he₂, -⟩, c₂⟩ := GlobalTheory.FrameStep.frameStep F E σ hσ (AF F) _ J x₂ a₂ B₂ J₂ h₂
  obtain ⟨d₂', ⟨e₂', he₂', -⟩, c₂'⟩ := GlobalTheory.FrameStep.frameStep F E σ hσ (AF F) _ J₂ y₂ b₂ C₂ J₀ h₂'
  obtain ⟨ν₁, n₁, -⟩ := GlobalTheory.T.existsUnique_stdHermitianFibreProduct_of_rank_ge_three F E σ hσ d b s _ J a₁ (by omega) h₁.1 h₁.2.1
  obtain ⟨ν₁', n₁', -⟩ := GlobalTheory.T.existsUnique_stdHermitianFibreProduct_of_rank_ge_three F E σ hσ d b s _ J₁ b₁ (by omega) h₁'.1 h₁'.2.1
  obtain ⟨ν₂, n₂, -⟩ := GlobalTheory.T.existsUnique_stdHermitianFibreProduct_of_rank_ge_three F E σ hσ d b s _ J a₂ (by omega) h₂.1 h₂.2.1
  obtain ⟨ν₂', n₂', -⟩ := GlobalTheory.T.existsUnique_stdHermitianFibreProduct_of_rank_ge_three F E σ hσ d b s _ J₂ b₂ (by omega) h₂'.1 h₂'.2.1
  obtain ⟨-, -, o₁, f₁, -⟩ := GlobalTheory.T.stdHermitianFibreMeasure_invariant_orbit_finite_nonzero F E σ hσ d b s _ J x₁ a₁ ν₁ h₁.1 h₁.2.1 h₁.2.2.1 n₁
  obtain ⟨-, i₁', o₁', f₁', -⟩ :=
    GlobalTheory.T.stdHermitianFibreMeasure_invariant_orbit_finite_nonzero F E σ hσ d b s _ J₁ y₁ b₁ ν₁' h₁'.1 h₁'.2.1 h₁'.2.2.1 n₁'
  obtain ⟨-, -, o₂, f₂, -⟩ := GlobalTheory.T.stdHermitianFibreMeasure_invariant_orbit_finite_nonzero F E σ hσ d b s _ J x₂ a₂ ν₂ h₂.1 h₂.2.1 h₂.2.2.1 n₂
  obtain ⟨-, i₂', o₂', f₂', -⟩ :=
    GlobalTheory.T.stdHermitianFibreMeasure_invariant_orbit_finite_nonzero F E σ hσ d b s _ J₂ y₂ b₂ ν₂' h₂'.1 h₂'.2.1 h₂'.2.2.1 n₂'
  obtain ⟨N₁, t₁, -⟩ := GlobalTheory.T.existsUnique_unitaryTwoStepPairMeasure F E σ hσ (AF F) _ J x₁ a₁ B₁ J₁ ν₁ ν₁' h₁ o₁ f₁ f₁' i₁'
  obtain ⟨N₂, t₂, -⟩ := GlobalTheory.T.existsUnique_unitaryTwoStepPairMeasure F E σ hσ (AF F) _ J x₂ a₂ B₂ J₂ ν₂ ν₂' h₂ o₂ f₂ f₂' i₂'
  obtain ⟨γ, hγ⟩ := exists_gamma h₁ h₁' h₂ h₂' hBC d₁ d₁' d₂
  have hN := GlobalTheory.T.adelicTwoStepMeasure_orthogonalBases_plane_compare F E σ hσ d b s _ J x₁ a₁ B₁ J₁ x₂ a₂ B₂ J₂ y₁ y₂ b₁ b₂ γ h₁ h₂ h₁'.2.1
    h₂'.2.1 h₁'.2.2.1 h₂'.2.2.1 hγ ν₁ ν₂ ν₁' ν₂' N₁ N₂ n₁ n₁' n₂ n₂' t₁ t₂
  set G : Matrix (Fin 2) (Fin 2) (AF F ⊗[F] E) :=
    (γ : Matrix (Fin 2) (Fin 2) E).map (inclR (F := F) (AF F)) with hG
  set G' : Matrix (Fin 2) (Fin 2) (AF F ⊗[F] E) :=
    ((γ⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map (inclR (F := F) (AF F)) with hG'
  have g1 : G * G' = 1 := by
    rw [hG, hG', ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have g2 : G' * G = 1 := by
    rw [hG, hG', ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hX : ratTup (F := F) (AF F) ![x₂ 0, B₂ *ᵥ y₂ 0] =
      lrAct 1 G (ratTup (F := F) (AF F) ![x₁ 0, B₁ *ᵥ y₁ 0]) := by
    rw [hγ, ratTup_lrAct]
  have cG : ∀ P : Matrix (Fin 2) (Fin 2) (AF F ⊗[F] E),
      Measurable (lrAct (M := M + 1 + 1) 1 P) := by
    intro P
    refine Continuous.measurable (continuous_pi fun a => continuous_pi fun i => ?_)
    simp only [lrAct, Matrix.one_mulVec]
    fun_prop
  have hι : ∀ h, emb (AF F) e₂ e₂' h = emb (AF F) e₁ e₁' h := by
    intro h
    obtain ⟨L, hL⟩ := leftInv h₁
    obtain ⟨L', hL'⟩ := leftInv h₁'
    have k1 := emb_fix (e' := e₂') he₂ h
    rw [hX, smul_lrAct] at k1
    have k2 := congrArg (lrAct 1 G') k1
    rw [lrAct_lrAct, lrAct_lrAct, g1, lrAct_one, lrAct_one] at k2
    obtain ⟨h', hh'⟩ := emb_surj (e' := e₁') hL he₁ _ k2
    have k3 := emb_rel he₁ he₁' h'
    have k4 := emb_rel he₂ he₂' h
    rw [← hBC, ← hh', k3] at k4
    have hLL : (L' * L) * (B₁ * C₁) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, hL']
    rw [← hh', mt_inj _ (cancel_mat _ hLL k4)]
  obtain ⟨-, t, mt₁, ht⟩ := GlobalTheory.OrbitSection.measurableSet_orbit_and_exists_section (HA (AF F) σ J) (Fin 2 → Fin (M + 1 + 1) → AF F ⊗[F] E)
    (ratTup (F := F) (AF F) ![x₁ 0, B₁ *ᵥ y₁ 0])
  have mt₂ : Measurable fun Y => t (lrAct 1 G' Y) := mt₁.comp (cG G')
  have ht₂ : ∀ Y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) ![x₂ 0, B₂ *ᵥ y₂ 0] = Y) →
      t (lrAct 1 G' Y) • ratTup (F := F) (AF F) ![x₂ 0, B₂ *ᵥ y₂ 0] = Y := by
    rintro Y ⟨g, rfl⟩
    rw [hX, smul_lrAct, smul_lrAct, lrAct_lrAct, g1, lrAct_one, ht _ ⟨g, rfl⟩]
  have cι : Continuous (emb (AF F) e₂ e₂') :=
    (continuous_subtype_val.comp (c₂ e₂ he₂).2).comp (continuous_subtype_val.comp (c₂' e₂' he₂').2)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [unfold_two h₁ he₁ he₁' (c₁ e₁ he₁).2 (c₁' e₁' he₁').2 r₁' r₁ n₁ n₁' o₁ o₁' t₁ hf mt₁ ht,
    unfold_two h₂ he₂ he₂' (c₂ e₂ he₂).2 (c₂' e₂' he₂').2 r₂' r₂ n₂ n₂' o₂ o₂' t₂ hf mt₂ ht₂,
    hN, lintegral_map (meas_avg μ₀ cι hf mt₂) (cG G)]
  simp only [lrAct_lrAct, g1, lrAct_one, hι]
end GlobalTheory.GaugeSquare
