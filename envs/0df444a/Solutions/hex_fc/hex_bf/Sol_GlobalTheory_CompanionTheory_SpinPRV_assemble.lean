-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinPRV.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:46.418038+00:00
-- url     : https://prove2.me/submissions/be10ccd0-34b0-4518-8b4f-c6848c5b3572

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVectorStatement
import Definitions.hex_cf.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeightStatement
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_7b.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightModuleStatement
import Definitions.hex_e8.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVectorStatement
import Definitions.hex_35.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeightStatement
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_52.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajan
import Theorems.hex_02.hex_7e.Thm_GlobalTheory_CompanionTheory_SpinPRV_tens_single
import Theorems.hex_67.hex_05.Thm_GlobalTheory_CompanionTheory_SpinPRV_tens_apply
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_CompanionTheory_SpinPRV_toLp_eq_sum_single
import Theorems.hex_e4.hex_d0.Thm_CompanionTheory_D_DSIC_hHWMap
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_f7.hex_e6.Thm_GlobalTheory_CompanionTheory_DSVerma_inner_sum
import Theorems.hex_fb.hex_21.Thm_GlobalTheory_CompanionTheory_RealCount_highestWeight_antitone_of_finiteDimensional_stable
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_f3.Thm_GlobalTheory_T_exists_highest_weight_module
import Theorems.hex_af.hex_b3.Thm_GlobalTheory_T_sl2_square_kills_vector
import Theorems.hex_50.hex_c3.Thm_GlobalTheory_T_spin_gl_relations_adjoint
import Theorems.hex_2c.hex_bd.Thm_GlobalTheory_T_spin_tensor_highest_weight
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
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
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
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
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
namespace GlobalTheory.CompanionTheory.SpinPRV
private theorem tensAct_tensAct_apply {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {ι : Type} [Fintype ι]
    (A : Fin n → Fin n → Module.End ℂ Z) (D : Fin n → Fin n → Matrix ι ι ℂ) (a b c d : Fin n)
    (x : PiLp 2 (fun _ : ι => Z)) (i : ι) :
    ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D a b (ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D c d x) i =
      A a b (A c d (x i)) + ∑ k, D c d i k • A a b (x k) + ∑ k, D a b i k • A c d (x k) +
        ∑ k, (D a b * D c d) i k • x k := by
  rw [tens_apply, tens_apply]
  simp only [tens_apply, map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun k j => (D a b i j * D c d j k) • x k)]
  abel
private theorem kRel_tensAct_of_glRel {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Fin n → Fin n → Module.End ℂ Z) (D : Fin n → Fin n → Matrix ι ι ℂ)
    (hA : Formalism.REAL.GlRel A) (hD : Formalism.REAL.GlRel D) :
    CompanionTheory.D.DSIC.KRel (fun _ => true) (ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D) := by
  intro a b c d _ _
  apply LinearMap.ext
  intro x
  ext i
  have e1 : A a b (A c d (x i)) - A c d (A a b (x i)) =
      ((if b = c then A a d else 0) - (if d = a then A c b else 0)) (x i) := by
    have := LinearMap.congr_fun (hA a b c d) (x i)
    simpa [Module.End.mul_apply] using this
  have e2 : ∑ k, (D a b * D c d) i k • x k - ∑ k, (D c d * D a b) i k • x k =
      ∑ k, ((if b = c then D a d else 0) - (if d = a then D c b else 0)) i k • x k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← sub_smul, ← Matrix.sub_apply, hD a b c d]
  have hl : (ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D a b * ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D c d -
      ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D c d * ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D a b) x i =
      (A a b (A c d (x i)) - A c d (A a b (x i))) +
        (∑ k, (D a b * D c d) i k • x k - ∑ k, (D c d * D a b) i k • x k) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, PiLp.sub_apply, tensAct_tensAct_apply]
    abel
  rw [hl, e1, e2]
  split_ifs <;> simp [tens_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib] <;> abel
private theorem kUnit_tensAct_of_adjoint {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {ι : Type} [Fintype ι]
    (A : Fin n → Fin n → Module.End ℂ Z) (D : Fin n → Fin n → Matrix ι ι ℂ)
    (hA : ∀ a b (x y : Z), inner ℂ (A a b x) y = inner ℂ x (A b a y))
    (hD : ∀ a b i j, star (D a b i j) = D b a j i) :
    CompanionTheory.D.DSIC.KUnit (fun _ => true) (ReciprocityTheory.ChartRestriction.DS.HW.tensAct A D) := by
  intro a b _ x y
  simp only [PiLp.inner_apply, tens_apply, inner_add_left, inner_add_right, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.sum_add_distrib, hA, starRingEnd_apply, hD]
  congr 1
  exact Finset.sum_comm
private theorem glRel_ext1Dual {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Fin n → Fin n → Matrix ι ι ℂ) (hG : Formalism.REAL.GlRel G) :
    Formalism.REAL.GlRel (ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual G) := by
  intro a b c d
  simp only [ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual, neg_mul_neg, ← Matrix.transpose_mul]
  rw [← Matrix.transpose_sub,
    show G c d * G a b - G a b * G c d = -(G a b * G c d - G c d * G a b) by abel, hG a b c d]
  split_ifs <;> simp [Matrix.transpose_sub] <;> abel
end GlobalTheory.CompanionTheory.SpinPRV
end
end

set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinPRV
open ReciprocityTheory.ChartRestriction.DS.HW
namespace GlobalTheory.CompanionTheory.SpinPRV
theorem _root_.solution {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ) (hc : IsCliff c)
    (q : ι → ℂ) (hq0 : q ≠ 0) (hq1 : ∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q)
    (hq2 : ∀ a b, a < b → spinM c b a *ᵥ q = 0)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Kf : Fin n → Fin n → Module.End ℂ V)
    (S : Submodule ℂ V) (ν : Fin n → ℤ) (v : V) (hK : Formalism.REAL.GlRel Kf)
    (hKu : ∀ a b (x y : V), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) (hfd : FiniteDimensional ℂ S)
    (hst : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (hvS : v ∈ S) (hv0 : v ≠ 0)
    (hv : Formalism.REAL.KHighest (fun _ => true) Kf (wtR ν) v) :
    ∃ w : Equiv.Perm (Fin n), Antitone (fun a => wtR ν (w a) - rhoV n (w a)) ∧ ∃ x : ι → V, x ≠ 0 ∧
        Formalism.REAL.KHighest (fun _ => true) (yF Kf c) (fun a => wtR ν (w a) - rhoV n (w a)) x := by
  classical
  have hdom : Antitone (wtR ν) :=
    GlobalTheory.CompanionTheory.RealCount.highestWeight_antitone_of_finiteDimensional_stable V Kf S (wtR ν) v hK hfd hst hvS hv0 hv
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Antitone (fun a => wtR ν (σ a) - rhoV n (σ a)) := by
    refine ⟨Tuple.sort (fun a => -(wtR ν a - rhoV n a)), ?_⟩
    intro x y hxy
    have := Tuple.monotone_sort (fun a => -(wtR ν a - rhoV n a)) hxy
    simp only [Function.comp] at this
    linarith
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨Z, iZ1, iZ2, iZ3, E, u, a0, hEgl, hEu, hu0, hu, hirr, ha0, haw, hah⟩ :=
    GlobalTheory.T.exists_highest_weight_module (fun a => wtR ν (σ a) - rhoV n (σ a)) hσ (-(((n : ℝ) - 1) / 2))
      (fun a => ⟨ν (σ a) + ((σ a : ℕ) : ℤ), by simp only [wtR, rhoV]; push_cast; ring⟩) σ
  have hay : ∀ y, E y y a0 = ((wtR ν y - rhoV n y : ℝ) : ℂ) • a0 := by
    intro y
    have := haw (σ.symm y)
    simpa using this
  have hadj : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (E i j ^ 2) a0 = 0 := by
    intro i j hij
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hne : i ≠ j := ne_of_lt hlt
    refine GlobalTheory.T.sl2_square_kills_vector E hEgl hEu hne ha0 (hay i) (hay j) ⟨ν i - ν j - 1, ?_⟩ ?_ ?_
    · simp only [wtR, rhoV]; rw [hij]; push_cast; ring
    · have := hdom hlt.le
      simp only [wtR, rhoV] at this ⊢
      rw [hij]; push_cast; linarith
    · rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with h | h
      · left; simpa using hah _ _ h
      · right; simpa using hah _ _ h
  obtain ⟨φ, hφq, hφup, hφdiag⟩ := GlobalTheory.T.spin_tensor_highest_weight c hc q hq0 hq1 hq2 E hEgl (wtR ν) a0 hay hadj
  have hφsum : ∀ f : ι → ℂ, φ f = ∑ j, f j • φ (Pi.single j 1) := by
    intro f
    conv_lhs => rw [show f = ∑ j, f j • (Pi.single j 1 : ι → ℂ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  have hcol : ∀ (M : Matrix ι ι ℂ) (i : ι), ∑ j, M j i • φ (Pi.single j 1) = φ (M *ᵥ Pi.single i 1) := by
    intro M i
    rw [hφsum (M *ᵥ Pi.single i 1)]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let t : PiLp 2 (fun _ : ι => Z) := WithLp.toLp 2 (fun i => φ (Pi.single i 1))
  have hETt : ∀ a b i, ReciprocityTheory.ChartRestriction.DS.HW.tensAct E (ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual (spinM c)) a b t i =
      E a b (φ (Pi.single i 1)) - φ (spinM c a b *ᵥ Pi.single i 1) := by
    intro a b i
    rw [tens_apply, ← hcol]
    simp [ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual, t, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]
  have hthigh : Formalism.REAL.KHighest (fun _ => true)
      (ReciprocityTheory.ChartRestriction.DS.HW.tensAct E (ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual (spinM c))) (wtR ν) t := by
    refine ⟨fun a => ?_, fun a b hab _ => ?_⟩
    · ext i
      rw [hETt, hφdiag]
      simp [t]
    · ext i
      rw [hETt, hφup a b hab]
      simp
  have ht0 : t ≠ 0 := by
    intro h
    apply ha0
    rw [← hφq, hφsum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : t j = 0 := by rw [h]; simp
    simp only [t, PiLp.toLp_apply] at this
    simp [this]
  have hDstar : ∀ a b i j, star (ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual (spinM c) a b i j) =
      ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual (spinM c) b a j i := by
    intro a b i j
    have := congrFun (congrFun ((GlobalTheory.T.spin_gl_relations_adjoint c hc).2 a b) i) j
    simp only [ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual, Matrix.neg_apply, Matrix.transpose_apply, star_neg,
      Matrix.conjTranspose_apply] at this ⊢
    rw [this]
  obtain ⟨ψ, hψt, hψeq⟩ := CompanionTheory.D.DSIC.hHWMap n (fun _ => true) (PiLp 2 (fun _ : ι => Z)) V
    (ReciprocityTheory.ChartRestriction.DS.HW.tensAct E (ReciprocityTheory.ChartRestriction.DS.HW.matrixFamilyDual (spinM c))) Kf (wtR ν) t v S
    (kRel_tensAct_of_glRel E _ hEgl (glRel_ext1Dual _ (GlobalTheory.T.spin_gl_relations_adjoint c hc).1))
    (kUnit_tensAct_of_adjoint E _ hEu hDstar) (fun a b c d _ _ => hK a b c d) (fun a b _ x y => hKu a b x y)
    ht0 hthigh hv hfd (fun a b _ w hw => hst a b w hw) hvS
  have hkey : ∀ a b (z : Z) (i : ι), ψ (WithLp.toLp 2 (Pi.single i (E a b z))) =
      Kf a b (ψ (WithLp.toLp 2 (Pi.single i z))) + ∑ j, spinM c a b i j • ψ (WithLp.toLp 2 (Pi.single j z)) := by
    intro a b z i
    have h1 := hψeq a b rfl (WithLp.toLp 2 (Pi.single i z))
    rw [tens_single, map_sub, map_sum] at h1
    simp only [map_smul] at h1
    rw [← h1]
    abel
  have hsm : ∀ (r : ℂ) (z : Z) (i : ι), ψ (WithLp.toLp 2 (Pi.single i (r • z))) =
      r • ψ (WithLp.toLp 2 (Pi.single i z)) := by
    intro r z i
    rw [show (Pi.single i (r • z) : ι → Z) = r • Pi.single i z by ext k; simp [Pi.single_apply]]
    rw [WithLp.toLp_smul, map_smul]
  refine ⟨fun i => ψ (WithLp.toLp 2 (Pi.single i u)), ?_, ?_⟩
  · intro hx
    have hall : ∀ i, ψ (WithLp.toLp 2 (Pi.single i u)) = 0 := fun i => congrFun hx i
    let W : Submodule ℂ Z :=
      { carrier := {z | ∀ i, ψ (WithLp.toLp 2 (Pi.single i z)) = 0}
        add_mem' := by
          intro z1 z2 h1 h2 i
          simp only [Set.mem_setOf_eq] at h1 h2 ⊢
          rw [Pi.single_add, WithLp.toLp_add, map_add, h1 i, h2 i, add_zero]
        zero_mem' := by
          intro i
          simp
        smul_mem' := by
          intro r z h i
          simp only [Set.mem_setOf_eq] at h ⊢
          rw [hsm, h i, smul_zero] }
    have hstabW : ∀ (a b : Fin n), ∀ z ∈ W, E a b z ∈ W := by
      intro a b z hz
      have hz' : ∀ j, ψ (WithLp.toLp 2 (Pi.single j z)) = 0 := hz
      show ∀ i, ψ (WithLp.toLp 2 (Pi.single i (E a b z))) = 0
      intro i
      rw [hkey]
      simp only [hz', map_zero, smul_zero, Finset.sum_const_zero, add_zero]
    have huW : u ∈ W := hall
    have hWtop : W = ⊤ := hirr W hstabW huW
    apply hv0
    rw [← hψt]
    show ψ (WithLp.toLp 2 (fun i => φ (Pi.single i 1))) = 0
    rw [toLp_eq_sum_single, map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hmem : φ (Pi.single i 1) ∈ W := by rw [hWtop]; trivial
    exact hmem i
  · have hy : ∀ a b, yF Kf c a b (fun i => ψ (WithLp.toLp 2 (Pi.single i u))) =
        fun i => ψ (WithLp.toLp 2 (Pi.single i (E a b u))) := by
      intro a b
      funext i
      rw [hkey]
      rfl
    refine ⟨fun a => ?_, fun a b hab _ => ?_⟩
    · rw [hy, hu.1 a]
      funext i
      rw [hsm]
      rfl
    · rw [hy, hu.2 a b hab rfl]
      funext i
      simp
end GlobalTheory.CompanionTheory.SpinPRV
