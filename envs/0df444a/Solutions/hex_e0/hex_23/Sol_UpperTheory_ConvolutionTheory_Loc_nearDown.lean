-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.nearDown
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:05.820239+00:00
-- url     : https://prove2.me/submissions/c9799692-b4ca-4ecd-b18b-db5f3b0e5175

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_71.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ConjDesc
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
import Definitions.hex_cb.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_TwOrbConj
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
import Definitions.hex_6c.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RigidNear
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_ff.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ExtCont
import Definitions.hex_ca.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_CentComm
import Definitions.hex_f6.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarComm
import Definitions.hex_bd.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarConj
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_Unimod
import Definitions.hex_0c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NearDown
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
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
import Theorems.hex_9e.hex_86.Thm_PositivityTheory_Rg_Tf_Loc_conj_twCent_mem_centralizer
import Theorems.hex_84.hex_2a.Thm_PositivityTheory_Rg_Tf_Loc_mem_twCent
import Theorems.hex_0c.hex_77.Thm_PositivityTheory_Rg_Tf_Loc_pow_succ_apply
import Theorems.hex_1d.hex_16.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_one
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left
import Theorems.hex_e3.hex_fc.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_succ
import Theorems.hex_67.hex_3d.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_twConj_of_pow_eq_one
import Theorems.hex_e9.hex_78.Thm_ReciprocityTheory_Gal_valuation_natCast_le_one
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
import Theorems.hex_86.hex_b3.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_ball_mono
import Theorems.hex_e3.hex_5e.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_exists_fixed_root
import Theorems.hex_e5.hex_7e.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_exists_radius
import Theorems.hex_78.hex_bc.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_isCompact_ball
import Theorems.hex_10.hex_43.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_isOpen_ball
import Theorems.hex_87.hex_68.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_pow_mem_ball
import Theorems.hex_c8.hex_0c.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_sg_mem_ball_iff
import Theorems.hex_a1.hex_61.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_valuation_natCast_le_one
import Theorems.hex_e8.hex_c7.Thm_UpperTheory_ConvolutionTheory_Loc_bridge
import Theorems.hex_ab.hex_f7.Thm_UpperTheory_ConvolutionTheory_Loc_conjDesc
import Theorems.hex_67.hex_8f.Thm_UpperTheory_ConvolutionTheory_Loc_normInj
import Theorems.hex_4a.hex_24.Thm_UpperTheory_ConvolutionTheory_Loc_orbProper
import Theorems.hex_bc.hex_a7.Thm_UpperTheory_ConvolutionTheory_Loc_quotDesc
import Theorems.hex_da.hex_59.Thm_UpperTheory_ConvolutionTheory_Loc_rigidNear
import Theorems.hex_3f.hex_5c.Thm_UpperTheory_ConvolutionTheory_Loc_rootConj
import Theorems.hex_8f.hex_e8.Thm_UpperTheory_ConvolutionTheory_Loc_twOrbConj
import Theorems.hex_ae.hex_2c.Thm_UpperTheory_V_Z_Tf_Orb_centComm
import Theorems.hex_84.hex_5b.Thm_UpperTheory_V_Z_Tf_Orb_extCont
import Theorems.hex_ef.hex_01.Thm_UpperTheory_V_Z_Tf_Orb_gLTop
import Theorems.hex_4f.hex_1c.Thm_UpperTheory_V_Z_Tf_Orb_haarComm
import Theorems.hex_c3.hex_e1.Thm_UpperTheory_V_Z_Tf_Orb_haarConj
import Theorems.hex_5d.hex_25.Thm_UpperTheory_V_Z_Tf_Orb_unimod
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg

section
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
end SlopeTestRemainingChoices
section p2mNearDownBd
variable {E : Type} [Field E] [ValuativeRel E] {n : ℕ}
private def p2mNearDownBd (s : ValueGroupWithZero E) (M : Matrix (Fin n) (Fin n) E) : Prop :=
  ∀ i j, valuation E (M i j) ≤ s
variable {s s' : ValueGroupWithZero E} {M N : Matrix (Fin n) (Fin n) E}
end p2mNearDownBd

attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
private theorem lim_ex (a : ℕ → E) (s : ℕ → ValueGroupWithZero E) (hs : ∀ m, s (m + 1) ≤ s m)
    (ha : ∀ m, valuation E (a (m + 1) - a m) ≤ s m) : ∃ L, ∀ m, valuation E (L - a m) ≤ s m := by
  have hT : T2Space E := by
    let := IsTopologicalAddGroup.rightUniformSpace E
    have := isUniformAddGroup_of_addCommGroup (G := E)
    infer_instance
  let S : ℕ → Set E := fun m => {y | valuation E (y - a m) ≤ s m}
  have hc : ∀ m, IsCompact (S m) := fun m => by
    have h := (IsNonarchimedeanLocalField.isCompact_closedBall E (s m)).image (continuous_add_const (a m))
    convert h using 1
    ext y
    constructor
    · intro hy
      exact ⟨y - a m, hy, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [S] using hz
  have hn : ∀ m, S (m + 1) ⊆ S m := fun m y hy => by
    have : y - a m = (y - a (m + 1)) + (a (m + 1) - a m) := by ring
    show valuation E (y - a m) ≤ s m
    rw [this]
    exact Valuation.map_add_le _ (le_trans hy (hs m)) (ha m)
  obtain ⟨L, hL⟩ := (hc 0).nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hn
    (fun m => ⟨a m, by simp [S]⟩) (fun m => (hc m).isClosed)
  exact ⟨L, fun m => Set.mem_iInter.mp hL m⟩
private theorem eq_zero_of_le_pow {x c R : ValueGroupWithZero E} (hc : c < 1) (h : ∀ m : ℕ, x ≤ c ^ m * R) :
    x = 0 := by
  by_contra hx
  have hA : MulArchimedean (ValueGroupWithZero E) := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have hR : R ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h 0)
  obtain ⟨m, hm⟩ := exists_pow_lt₀ hc (Units.mk0 (x / R) (div_ne_zero hx hR))
  have := h m
  rw [Units.val_mk0, lt_div_iff₀ (zero_lt_iff.mpr hR)] at hm
  exact absurd this (not_le.mpr hm)
private theorem fix_ex {ι κ : Type} (f : Matrix ι κ E → Matrix ι κ E) (c R : ValueGroupWithZero E) (hc : c < 1)
    (hm : ∀ x, (∀ i j, valuation E (x i j) ≤ R) → ∀ i j, valuation E (f x i j) ≤ R)
    (hl : ∀ x y s, (∀ i j, valuation E (x i j) ≤ R) → (∀ i j, valuation E (y i j) ≤ R) →
      (∀ i j, valuation E ((x - y) i j) ≤ s) → ∀ i j, valuation E ((f x - f y) i j) ≤ c * s) :
    ∃ x, (∀ i j, valuation E (x i j) ≤ R) ∧ f x = x := by
  let a : ℕ → Matrix ι κ E := fun m => f^[m] 0
  have hs : ∀ m, a (m + 1) = f (a m) := fun m => Function.iterate_succ_apply' _ _ _
  have h0 : a 0 = 0 := rfl
  have hb : ∀ m i j, valuation E (a m i j) ≤ R := by
    intro m
    induction m with
    | zero => intro i j; simp [h0]
    | succ m ih => rw [hs]; exact hm _ ih
  have hd : ∀ m i j, valuation E ((a (m + 1) - a m) i j) ≤ c ^ m * R := by
    intro m
    induction m with
    | zero => intro i j; simpa [h0] using hb 1 i j
    | succ m ih =>
      intro i j
      have := hl _ _ _ (hb (m + 1)) (hb m) ih i j
      rw [← hs, ← hs] at this
      rwa [pow_succ', mul_assoc]
  have hdec : ∀ m, c ^ (m + 1) * R ≤ c ^ m * R := fun m => by
    rw [pow_succ', mul_assoc]
    exact mul_le_of_le_one_left' hc.le
  choose L hL using fun i j => lim_ex (fun m => a m i j) (fun m => c ^ m * R) hdec (fun m => hd m i j)
  have hLR : ∀ i j, valuation E (L i j) ≤ R := fun i j => by simpa [h0] using hL i j 0
  refine ⟨Matrix.of L, hLR, ?_⟩
  ext i j
  rw [← sub_eq_zero, ← (valuation E).zero_iff]
  refine eq_zero_of_le_pow (R := R) hc fun m => ?_
  have h1 := hl (Matrix.of L) (a m) _ hLR (hb m) (fun i j => hL i j m) i j
  rw [← hs, ← mul_assoc, ← pow_succ'] at h1
  have h2 := hL i j (m + 1)
  have : f (Matrix.of L) i j - Matrix.of L i j = (f (Matrix.of L) - a (m + 1)) i j - (L i j - a (m + 1) i j) := by
    simp
  rw [this]
  exact (Valuation.map_sub_le _ h1 h2).trans (hdec m)
omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem lin_ex (σ : E ≃+* E) (q : ℕ) (hi : ∀ x, valuation E (σ x) = valuation E x)
    (ho : ∀ x, σ^[q] x = x) (hq : (q : E) ≠ 0) :
    ∃ t p : E →+ E, (∀ x, σ (t x) = t x) ∧ (∀ x, t x + σ (p x) - p x = x) ∧
      (∀ x, valuation E (t x) ≤ valuation E x / valuation E (q : E)) ∧
      (∀ x, valuation E (p x) ≤ valuation E x / valuation E (q : E)) := by
  have hp : ∀ (j : ℕ) x, (σ ^ j) x = σ^[j] x := fun j x => by
    rw [RingAut.coe_pow]
  have hiv : ∀ (j : ℕ) x, valuation E (σ^[j] x) = valuation E x := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hi, ih]
  have hadd : ∀ (j : ℕ) x y, σ^[j] (x + y) = σ^[j] x + σ^[j] y := fun j x y => by
    rw [← hp, ← hp, ← hp, map_add]
  have hn : ∀ j : ℕ, valuation E (j : E) ≤ 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)
  refine ⟨AddMonoidHom.mk' (fun x => (∑ j ∈ Finset.range q, σ^[j] x) / q) ?_,
    AddMonoidHom.mk' (fun x => (∑ j ∈ Finset.range q, (j : E) * σ^[j] x) / q) ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [hadd, Finset.sum_add_distrib, add_div]
  · intro x y
    simp only [hadd, mul_add, Finset.sum_add_distrib, add_div]
  · intro x
    simp only [AddMonoidHom.mk'_apply, map_div₀, map_natCast, map_sum]
    congr 1
    have h1 := Finset.sum_range_succ (fun j => σ^[j] x) q
    have h2 := Finset.sum_range_succ' (fun j => σ^[j] x) q
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id, ho] at h1 h2
    exact add_right_cancel (h2.symm.trans h1)
  · intro x
    simp only [AddMonoidHom.mk'_apply, map_div₀, map_natCast, map_sum, map_mul]
    have h1 := Finset.sum_range_succ (fun j => (j : E) * σ^[j] x) q
    have h2 := Finset.sum_range_succ' (fun j => (j : E) * σ^[j] x) q
    have h3 := Finset.sum_range_succ (fun j => σ^[j] x) q
    have h4 := Finset.sum_range_succ' (fun j => σ^[j] x) q
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id, ho, Nat.cast_succ, add_mul, one_mul,
      Finset.sum_add_distrib, Nat.cast_zero, zero_mul, add_zero] at h1 h2 h3 h4
    field_simp
    linear_combination h1 - h2 - h3 + h4
  · intro x
    simp only [AddMonoidHom.mk'_apply, map_div₀]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Valuation.map_sum_le _ fun j _ => (hiv j x).le) le_rfl
  · intro x
    simp only [AddMonoidHom.mk'_apply, map_div₀]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' (Valuation.map_sum_le _ fun j _ => ?_) le_rfl
    rw [map_mul, hiv]
    exact mul_le_of_le_one_left' (hn j)
end SlopeTestRemainingChoices
section p2mNearDownBd
variable {E : Type} [Field E] [ValuativeRel E] {n : ℕ}
variable {s s' : ValueGroupWithZero E} {M N : Matrix (Fin n) (Fin n) E}
private theorem p2mNearDownBd.mono (h : p2mNearDownBd s M) (hs : s ≤ s') : p2mNearDownBd s' M := fun i j => (h i j).trans hs
private theorem p2mNearDownBd.add (h : p2mNearDownBd s M) (h' : p2mNearDownBd s N) : p2mNearDownBd s (M + N) := fun i j =>
  Valuation.map_add_le _ (h i j) (h' i j)
private theorem p2mNearDownBd.sub (h : p2mNearDownBd s M) (h' : p2mNearDownBd s N) : p2mNearDownBd s (M - N) := fun i j =>
  Valuation.map_sub_le _ (h i j) (h' i j)
private theorem p2mNearDownBd.neg (h : p2mNearDownBd s M) : p2mNearDownBd s (-M) := fun i j => by simpa using h i j
private theorem p2mNearDownBd.mul (h : p2mNearDownBd s M) (h' : p2mNearDownBd s' N) : p2mNearDownBd (s * s') (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul' (h i k) (h' k j)
private theorem p2mNearDownBd.mul' (h : p2mNearDownBd s M) (h' : p2mNearDownBd s' N) : p2mNearDownBd (s' * s) (M * N) := mul_comm s s' ▸ h.mul h'
private theorem p2mNearDownBd.mul_one_left (h : p2mNearDownBd 1 M) (h' : p2mNearDownBd s N) : p2mNearDownBd s (M * N) := one_mul s ▸ h.mul h'
private theorem p2mNearDownBd.isUnit [TopologicalSpace E] [IsNonarchimedeanLocalField E] (h : p2mNearDownBd s M) (hs : s < 1) :
    IsUnit (1 + M) := by
  obtain ⟨N, -, hN⟩ := fix_ex (fun N => -M - M * N) s s hs
    (fun x hx => h.neg.sub ((h.mono hs.le).mul_one_left hx))
    (fun x y s' _ _ hd => by
      have : (-M - M * x) - (-M - M * y) = -(M * (x - y)) := by noncomm_ring
      show p2mNearDownBd _ ((-M - M * x) - (-M - M * y))
      rw [this]
      exact (h.mul hd).neg)
  have : (1 + M) * (1 + N) = 1 := by
    have : (1 + M) * (1 + N) = 1 + (N - (-M - M * N)) := by noncomm_ring
    rw [this, hN, sub_self, add_zero]
  exact IsUnit.of_mul_eq_one _ this
end p2mNearDownBd
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
private theorem p2m_nearDown_openNear :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ r ρ : ValueGroupWithZero E, r < valuation E (q : E) → ρ ≤ r →
      ∀ u₀ ∈ ball n r, sg σ u₀ = u₀ → ∀ g ∈ ball n (ρ * valuation E (q : E)),
        ∃ k ∈ ball n ρ, ∃ u ∈ ball n ρ, sg σ u = u ∧ u₀ * g = k⁻¹ * (u₀ * u) * sg σ k := by
  intro E _ _ _ _ n σ q hC r ρ hr hρ u₀ hu₀ _ g hg
  have hw0 : valuation E (q : E) ≠ 0 := (lt_of_le_of_lt zero_le hr).ne'
  have hq : (q : E) ≠ 0 := by simpa using hw0
  have hn : ∀ j : ℕ, valuation E (j : E) ≤ 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)
  obtain ⟨t, p, ht, htp, hvt, hvp⟩ := lin_ex σ q hC.isom hC.ord hq
  set w := valuation E (q : E) with hw
  have hw1 : w ≤ 1 := hn q
  have hr1 : r < 1 := hr.trans_le hw1
  obtain ⟨A, hA⟩ : ∃ A, (u₀ : Matrix (Fin n) (Fin n) E) = 1 + A := ⟨u₀ - 1, by abel⟩
  obtain ⟨X, hX⟩ : ∃ X, (g : Matrix (Fin n) (Fin n) E) = 1 + X := ⟨g - 1, by abel⟩
  have bA : p2mNearDownBd r A := fun i j => by simpa [hA] using hu₀ i j
  have bX : p2mNearDownBd (ρ * w) X := fun i j => by simpa [hX] using hg i j
  have hρw : ρ * w ≤ r := (mul_le_of_le_one_right' hw1).trans hρ
  have hrρ : r * ρ ≤ ρ * w := by rw [mul_comm]; exact mul_le_mul' le_rfl hr.le
  have bA1 : p2mNearDownBd 1 A := bA.mono hr1.le
  have bB : p2mNearDownBd r (A + X + A * X) := (bA.add (bX.mono hρw)).add (bA1.mul_one_left (bX.mono hρw))
  let U : Matrix (Fin n) (Fin n) E → Matrix (Fin n) (Fin n) E := fun Y => Y.map t
  let K : Matrix (Fin n) (Fin n) E → Matrix (Fin n) (Fin n) E := fun Y => Y.map p
  let S : Matrix (Fin n) (Fin n) E → Matrix (Fin n) (Fin n) E := fun Y => (Y.map p).map σ
  have hdiv : ∀ {a b : ValueGroupWithZero E}, a ≤ b → a / w ≤ b / w := fun h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  have bU : ∀ {s Y}, p2mNearDownBd s Y → p2mNearDownBd (s / w) (U Y) := fun h i j => (hvt _).trans (hdiv (h i j))
  have bK : ∀ {s Y}, p2mNearDownBd s Y → p2mNearDownBd (s / w) (K Y) := fun h i j => (hvp _).trans (hdiv (h i j))
  have bS : ∀ {s Y}, p2mNearDownBd s Y → p2mNearDownBd (s / w) (S Y) := fun h i j =>
    (hC.isom _).le.trans ((hvp _).trans (hdiv (h i j)))
  have hcan : ρ * w / w = ρ := mul_div_cancel_right₀ _ hw0
  have bU' : ∀ {Y}, p2mNearDownBd (ρ * w) Y → p2mNearDownBd ρ (U Y) := fun h => hcan ▸ bU h
  have bK' : ∀ {Y}, p2mNearDownBd (ρ * w) Y → p2mNearDownBd ρ (K Y) := fun h => hcan ▸ bK h
  have bS' : ∀ {Y}, p2mNearDownBd (ρ * w) Y → p2mNearDownBd ρ (S Y) := fun h => hcan ▸ bS h
  have sU : ∀ Y Z, U (Y - Z) = U Y - U Z := fun Y Z => by ext i j; simp [U]
  have sK : ∀ Y Z, K (Y - Z) = K Y - K Z := fun Y Z => by ext i j; simp [K]
  have sS : ∀ Y Z, S (Y - Z) = S Y - S Z := fun Y Z => by ext i j; simp [S]
  obtain ⟨Y, bY, hY⟩ := fix_ex
    (fun Y => X + A * X + K Y * (A + X + A * X) - U Y * S Y - A * U Y - A * S Y - A * (U Y * S Y))
    (r / w) (ρ * w) ((div_lt_one₀ (zero_lt_iff.mpr hw0)).mpr hr)
    (fun Y hY => by
      have hUS : p2mNearDownBd (ρ * w) (U Y * S Y) := (((bU' hY).mono hρ).mul (bS' hY)).mono hrρ
      exact (((((bX.add (bA1.mul_one_left bX)).add (((bK' hY).mul' bB).mono hrρ)).sub hUS).sub
        ((bA.mul (bU' hY)).mono hrρ)).sub ((bA.mul (bS' hY)).mono hrρ)).sub (bA1.mul_one_left hUS))
    (fun Y Z s hY hZ hd => by
      have e : r / w * s = r * (s / w) := by rw [div_mul_eq_mul_div, mul_div_assoc]
      have hUS : p2mNearDownBd (r * (s / w)) (U (Y - Z) * S Y + U Z * S (Y - Z)) :=
        ((bU hd).mul' ((bS' hY).mono hρ)).add (((bU' hZ).mono hρ).mul (bS hd))
      have : (X + A * X + K Y * (A + X + A * X) - U Y * S Y - A * U Y - A * S Y - A * (U Y * S Y)) -
          (X + A * X + K Z * (A + X + A * X) - U Z * S Z - A * U Z - A * S Z - A * (U Z * S Z)) =
          K (Y - Z) * (A + X + A * X) - (U (Y - Z) * S Y + U Z * S (Y - Z)) - A * U (Y - Z) - A * S (Y - Z) -
            A * (U (Y - Z) * S Y + U Z * S (Y - Z)) := by
        rw [sU, sK, sS]; noncomm_ring
      show p2mNearDownBd _ ((X + A * X + K Y * (A + X + A * X) - U Y * S Y - A * U Y - A * S Y - A * (U Y * S Y)) -
          (X + A * X + K Z * (A + X + A * X) - U Z * S Z - A * U Z - A * S Z - A * (U Z * S Z)))
      rw [this, e]
      exact (((((bK hd).mul' bB).sub hUS).sub (bA.mul (bU hd))).sub (bA.mul (bS hd))).sub
        (bA1.mul_one_left hUS))
  have hlin : U Y + S Y - K Y = Y := by ext i j; simpa [U, S, K] using htp (Y i j)
  have hρ1 : ρ < 1 := hρ.trans_lt hr1
  obtain ⟨k, hk⟩ := (bK' bY).isUnit hρ1
  obtain ⟨u, hu⟩ := (bU' bY).isUnit hρ1
  have hsg : ∀ x : GL (Fin n) E, ((sg σ x : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (x : Matrix (Fin n) (Fin n) E).map σ := fun x => rfl
  have hsk : ((sg σ k : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 + S Y := by
    rw [hsg, hk]; ext i j; simp [S, K, Matrix.one_apply, apply_ite σ]
  refine ⟨k, fun i j => by simpa [hk] using bK' bY i j, u, fun i j => by simpa [hu] using bU' bY i j, ?_, ?_⟩
  · apply Units.ext
    rw [hsg, hu]; ext i j; simp [U, ht, Matrix.one_apply, apply_ite σ]
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    apply Units.ext
    simp only [Units.val_mul, hsk, hk, hu, hA, hX]
    rw [← sub_eq_zero]
    have : (1 + K Y) * ((1 + A) * (1 + X)) - (1 + A) * (1 + U Y) * (1 + S Y) =
        (X + A * X + K Y * (A + X + A * X) - U Y * S Y - A * U Y - A * S Y - A * (U Y * S Y)) -
          (U Y + S Y - K Y) := by noncomm_ring
    rw [this, hlin]
    exact sub_eq_zero.mpr hY
end UpperTheory.ConvolutionTheory.Loc

end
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc.NearIdentityDescent
open UpperTheory.ConvolutionTheory.Loc.BallG
private theorem sb_of_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {U : Set X} (hU : IsCompact U)
    {p : X → Y} (hp : Continuous p) (ho : IsOpen (p '' U)) {a : X → ℂ} (ha : IsLocallyConstant a) {f : Y → ℂ}
    (h1 : ∀ u ∈ U, f (p u) = a u) (h2 : ∀ y, y ∉ p '' U → f y = 0) : f ∈ SB Y := by
  refine ⟨fun s => ?_, HasCompactSupport.intro (hU.image hp) h2⟩
  rw [← isClosed_compl_iff, ← Set.preimage_compl]
  generalize sᶜ = t
  have hc : IsClosed (a ⁻¹' t) := by
    rw [← isOpen_compl_iff, ← Set.preimage_compl]
    exact ha _
  have e : f ⁻¹' t = p '' (U ∩ a ⁻¹' t) ∪ ((p '' U)ᶜ ∩ {_y | (0 : ℂ) ∈ t}) := by
    ext y
    by_cases hy : y ∈ p '' U
    · obtain ⟨u, hu, rfl⟩ := hy
      constructor
      · intro h
        exact Or.inl ⟨u, ⟨hu, by rwa [Set.mem_preimage, h1 u hu] at h⟩, rfl⟩
      · rintro (⟨u', ⟨hu', h⟩, e⟩ | ⟨h, -⟩)
        · rw [Set.mem_preimage, ← e, h1 u' hu']
          exact h
        · exact absurd ⟨u, hu, rfl⟩ h
    · rw [Set.mem_preimage, h2 y hy]
      constructor
      · exact fun h => Or.inr ⟨hy, h⟩
      · rintro (⟨u', ⟨hu', -⟩, e⟩ | ⟨-, h⟩)
        · exact absurd ⟨u', hu', e⟩ hy
        · exact h
  rw [e]
  exact ((hU.inter_right hc).image hp).isClosed.union (ho.isClosed_compl.inter isClosed_const)
private theorem avg_locConst {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    (μ : Measure G) {θ : G → G} (hθ : Continuous θ) {K : Set G} (hK : IsCompact K) (hm : MeasurableSet K) {φ : G → ℂ}
    (hφ : IsLocallyConstant φ) : IsLocallyConstant fun u => ∫ κ in K, φ (κ⁻¹ * u * θ κ) ∂μ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u₀
  have h : ∀ᶠ u in nhds u₀, ∀ κ ∈ K, φ (κ⁻¹ * u * θ κ) = φ (κ⁻¹ * u₀ * θ κ) := by
    refine hK.eventually_forall_of_forall_eventually fun κ _ => ?_
    have h1 := (hφ.comp_continuous (f := fun z : G × G => z.2⁻¹ * z.1 * θ z.2) (by fun_prop)).eventually_eq (u₀, κ)
    have h2 := (hφ.comp_continuous (f := fun z : G × G => z.2⁻¹ * u₀ * θ z.2) (by fun_prop)).eventually_eq (u₀, κ)
    filter_upwards [h1, h2] with z hz1 hz2
    exact hz1.trans hz2.symm
  filter_upwards [h] with u hu
  exact setIntegral_congr_fun hm hu
private theorem quot_zero {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (H : Subgroup G) (ν : Measure H) {F : G → ℂ}
    (h : ∀ g, F g = 0) : quotIntegral μ H ν F = 0 := by
  simp [quotIntegral, h]
private theorem quot_const_mul {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (H : Subgroup G) (ν : Measure H) (c : ℂ)
    (F : G → ℂ) : quotIntegral μ H ν (fun g => c * F g) = c * quotIntegral μ H ν F := by
  unfold quotIntegral
  split_ifs
  · rw [← integral_const_mul]
    simp only [mul_assoc]
  · simp
section Alg
variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
private theorem incl_inj : Function.Injective (incl : GL (Fin n) k → GL (Fin n) E) := fun x y h => by
  ext i j
  exact (algebraMap k E).injective (congrArg (fun g : GL (Fin n) E => (g : Matrix (Fin n) (Fin n) E) i j) h)
private theorem sigma_incl (σ : E ≃ₐ[k] E) (y : GL (Fin n) k) : sigmaGL σ (incl y : GL (Fin n) E) = incl y := by
  ext i j
  exact σ.commutes _
private theorem norm_incl (σ : E ≃ₐ[k] E) (y : GL (Fin n) k) :
    normGL σ (incl y : GL (Fin n) E) = incl (y ^ Module.finrank k E) := by
  unfold normGL
  induction Module.finrank k E with
  | zero => simp
  | succ m ih =>
    rw [twNorm_succ, ih, pow_succ y, map_mul]
    congr 1
    clear ih
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ_apply, sigma_incl, ih]
private theorem sep_incl (γ : GL (Fin n) k) :
    ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable ↔ IsRegSemisimple γ := by
  have e : ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = (γ : Matrix (Fin n) (Fin n) k).map (algebraMap k E) := rfl
  rw [e, Matrix.charpoly_map, Polynomial.separable_map]
  rfl
private theorem sep_conj (x h : GL (Fin n) E) : ((h * x * h⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
    (x : Matrix (Fin n) (Fin n) E).charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
private theorem comm_of_sep {a x y : GL (Fin n) E} (ha : (a : Matrix (Fin n) (Fin n) E).charpoly.Separable)
    (hx : x * a = a * x) (hy : y * a = a * y) : x * y = y * x :=
  Units.ext (UpperTheory.V.Z.Tf.Orb.centComm E n a x y ha (congrArg Units.val hx) (congrArg Units.val hy))
private theorem theta_pow [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E) :
    (sigmaGL σ : Monoid.End (GL (Fin n) E)) ^ Module.finrank k E = 1 := by
  rw [← sigmaGL_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', sigmaGL_one]
private theorem mem_twCent_conj {G : Type} [Group G] (θ : Monoid.End G) (δ g x : G) :
    x ∈ twCent θ δ ↔ g⁻¹ * x * g ∈ twCent θ (twConj θ g δ) := by
  rw [mem_twCent, mem_twCent, twConj, map_mul, map_mul, map_inv]
  constructor
  · intro h
    calc _ = g⁻¹ * (x⁻¹ * δ * θ x) * θ g := by group
      _ = _ := by rw [h]
  · intro h
    calc _ = g * ((g⁻¹ * x * g)⁻¹ * (g⁻¹ * δ * θ g) * ((θ g)⁻¹ * θ x * θ g)) * (θ g)⁻¹ := by group
      _ = _ := by rw [h]; group
end Alg
section Loc
variable {k E : Type} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] {σ : E ≃ₐ[k] E}
  (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ} {r : ValueGroupWithZero E}
  (hr : r < valuation E (Module.finrank k E : E))
include hr in
private theorem root_conj {u u' y : GL (Fin n) k} (hu : (incl u : GL (Fin n) E) ∈ ball n r) (hu' : (incl u' : GL (Fin n) E) ∈ ball n r)
    (h : y⁻¹ * u ^ Module.finrank k E * y = u' ^ Module.finrank k E) : y⁻¹ * u * y = u' := by
  apply incl_inj (E := E)
  rw [map_mul, map_mul, map_inv]
  refine rootConj E n _ r hr _ hu _ hu' _ ?_
  rw [← map_pow, ← map_pow, ← h, map_mul, map_mul, map_inv]
include hgen hr in
private theorem rigid {u u' y y' : GL (Fin n) k} (hu : (incl u : GL (Fin n) E) ∈ ball n r) (hu' : (incl u' : GL (Fin n) E) ∈ ball n r)
    {g : GL (Fin n) E} (h : g⁻¹ * incl (y * u * y⁻¹) * sigmaGL σ g = incl (y' * u' * y'⁻¹)) : ∃ x : GL (Fin n) k, incl x = g := by
  obtain ⟨hc, -, hb⟩ := bridge k E σ
  obtain ⟨x, hx⟩ := ((hb n).2.2.1 hgen ((incl y)⁻¹ * g * incl y')).mp
    (rigidNear E n σ _ hc r hr _ hu _ hu' (sigma_incl σ u) (sigma_incl σ u') _ (by
      show _ * _ * sigmaGL σ _ = _
      simp only [map_mul, map_inv, sigma_incl] at h ⊢
      calc _ = (incl y')⁻¹ * (g⁻¹ * (incl y * incl u * (incl y)⁻¹) * sigmaGL σ g) * incl y' := by group
        _ = _ := by rw [h]; group))
  exact ⟨y * x * y'⁻¹, by rw [map_mul, map_mul, map_inv, hx]; group⟩
include hgen hr in
private theorem near {g : GL (Fin n) E} (hg : g ∈ ball n (r * valuation E (Module.finrank k E : E))) :
    ∃ κ ∈ ball n r, ∃ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r ∧ g = κ⁻¹ * incl u * sigmaGL σ κ := by
  obtain ⟨hc, -, hb⟩ := bridge k E σ
  obtain ⟨κ, hκ, u, hu, hf, e⟩ := p2m_nearDown_openNear E n σ _ hc r r hr le_rfl 1 (fun i j => by simp) (map_one _) g hg
  obtain ⟨u, rfl⟩ := ((hb n).2.2.1 hgen u).mp hf
  rw [one_mul, one_mul] at e
  exact ⟨κ, hκ, u, hu, e⟩
include hgen hr in
private theorem cent_eq {u : GL (Fin n) k} (hu : (incl u : GL (Fin n) E) ∈ ball n r) (y : GL (Fin n) k) :
    twCent (sigmaGL σ) (incl (y * u * y⁻¹) : GL (Fin n) E) =
      (Subgroup.centralizer {y * u ^ Module.finrank k E * y⁻¹}).map incl := by
  ext x
  rw [mem_twCent, Subgroup.mem_map]
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := rigid hgen hr hu hu h
    refine ⟨x, ?_, rfl⟩
    rw [sigma_incl, ← map_inv, ← map_mul, ← map_mul] at h
    have h1 := incl_inj h
    rw [Subgroup.mem_centralizer_singleton_iff, ← conj_pow]
    refine (Commute.pow_right ?_ _).eq
    calc x * (y * u * y⁻¹) = x * (x⁻¹ * (y * u * y⁻¹) * x) := by rw [h1]
      _ = _ := by group
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    have h1 := root_conj hr hu hu (y := y⁻¹ * x * y) (by
      calc _ = y⁻¹ * x⁻¹ * (y * u ^ Module.finrank k E * y⁻¹ * x) * y := by group
        _ = _ := by rw [← hx]; group)
    rw [sigma_incl, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    calc _ = y * ((y⁻¹ * x * y)⁻¹ * u * (y⁻¹ * x * y)) * y⁻¹ := by group
      _ = _ := by rw [h1]
include hgen hr in
private theorem exists_push (hr0 : 0 < r) {a : GL (Fin n) k → ℂ} (ha : IsLocallyConstant a) :
    ∃ f ∈ SB (GL (Fin n) k), (∀ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r → f (u ^ Module.finrank k E) = a u) ∧
      ∀ γ, (¬ ∃ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r ∧ u ^ Module.finrank k E = γ) → f γ = 0 := by
  classical
  obtain ⟨hc, -, hb⟩ := bridge k E σ
  have hj := (hb n).2.2.2.1
  haveI := (UpperTheory.V.Z.Tf.Orb.gLTop k n).2.2.1
  have hr1 : r < 1 := hr.trans_le (valuation_natCast_le_one _)
  let f : GL (Fin n) k → ℂ := fun γ =>
    if h : ∃ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r ∧ u ^ Module.finrank k E = γ then a h.choose else 0
  have h1 : ∀ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r → f (u ^ Module.finrank k E) = a u := by
    intro u hu
    have h : ∃ u' : GL (Fin n) k, (incl u' : GL (Fin n) E) ∈ ball n r ∧ u' ^ Module.finrank k E = u ^ Module.finrank k E :=
      ⟨u, hu, rfl⟩
    have := root_conj hr (y := 1) h.choose_spec.1 hu (by simpa using h.choose_spec.2)
    simp only [f, dif_pos h]
    rw [inv_one, one_mul, mul_one] at this
    exact congrArg a this
  have h2 : ∀ γ, (¬ ∃ u : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r ∧ u ^ Module.finrank k E = γ) → f γ = 0 :=
    fun γ h => dif_neg h
  refine ⟨f, sb_of_push (U := incl ⁻¹' ball (E := E) n r) (hj.isCompact_preimage (isCompact_ball hr1))
    (p := fun u => u ^ Module.finrank k E) (continuous_pow _) ?_ ha h1 h2, h1, h2⟩
  have e : (fun u : GL (Fin n) k => u ^ Module.finrank k E) '' (incl ⁻¹' ball (E := E) n r) =
      incl ⁻¹' ball (E := E) n (r * valuation E (Module.finrank k E : E)) := by
    ext γ
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_preimage, map_pow]
      exact pow_mem_ball hr hu
    · intro hγ
      obtain ⟨u, hu, hf, huq⟩ := exists_fixed_root hc.isom hr hγ (sigma_incl σ γ)
      obtain ⟨u, rfl⟩ := ((hb n).2.2.1 hgen u).mp hf
      exact ⟨u, hu, incl_inj (by rw [map_pow, huq])⟩
  rw [e]
  exact (isOpen_ball (mul_pos hr0 (hr0.trans hr)).ne').preimage hj.continuous
end Loc
end UpperTheory.ConvolutionTheory.Loc.NearIdentityDescent
end

set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open UpperTheory.ConvolutionTheory.Loc.NearIdentityDescent UpperTheory.ConvolutionTheory.Loc.BallG UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
        [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], ∀ σ : E ≃ₐ[k] E, (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) →
      ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
        (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k)), μE.IsHaarMeasure → μk.IsHaarMeasure → ∃ ρ : ValueGroupWithZero E, 0 < ρ ∧ ∀ φ ∈ SB (GL (Fin n) E), Function.support φ ⊆ ball n ρ →
        ∃ f ∈ SB (GL (Fin n) k), Match σ μE μk φ f := by
  intro k E _ _ _ _ _ _ _ _ _ _ _ _ _ σ hgen n _ _ _ _ μE μk hμE hμk
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨hc, -, hb⟩ := bridge k E σ
  have hj := (hb n).2.2.2.1
  obtain ⟨_, _, _, -⟩ := gLTop E n
  obtain ⟨_, _, _, -⟩ := gLTop k n
  have hθ : Continuous (sigmaGL σ : GL (Fin n) E → GL (Fin n) E) := ((extCont k E).2.2 n).2 σ
  obtain ⟨r, hr0, hr⟩ := exists_radius (w := valuation E (Module.finrank k E : E))
    ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hc.pos.ne'))
  have hq1 := valuation_natCast_le_one (E := E) (Module.finrank k E)
  have hr1 : r < 1 := hr.trans_le hq1
  refine ⟨r * valuation E (Module.finrank k E : E), mul_pos hr0 (hr0.trans hr), fun φ hφ hs => ?_⟩
  set K := ballSub n r hr1 with hK
  have hKo : IsOpen (K : Set (GL (Fin n) E)) := isOpen_ball hr0.ne'
  have hKc : IsCompact (K : Set (GL (Fin n) E)) := isCompact_ball hr1
  set c : ℂ := (((μk (K.comap (incl : GL (Fin n) k →* GL (Fin n) E))).toReal⁻¹ : ℝ) : ℂ) with hcdef
  set A : GL (Fin n) E → ℂ := fun u => ∫ κ in (K : Set (GL (Fin n) E)), φ (κ⁻¹ * u * sigmaGL σ κ) ∂μE with hA
  have hAl : IsLocallyConstant A := avg_locConst μE hθ hKc hKo.measurableSet hφ.1
  obtain ⟨f, hf, h1, h2⟩ := exists_push hgen hr hr0 (a := fun u => c * A (incl u))
    ((hAl.comp_continuous hj.continuous).comp fun z => c * z)
  have hA0 : ∀ w, w ∉ ball n r → A w = 0 := by
    intro w hw
    refine setIntegral_eq_zero_of_forall_eq_zero fun κ hκ => ?_
    by_contra h
    have h3 : κ⁻¹ * w * sigmaGL σ κ ∈ K := ball_mono (mul_le_of_le_one_right' hq1) (hs h)
    have h4 : sigmaGL σ κ ∈ K := (sg_mem_ball_iff hc.isom).mpr hκ
    have h5 := K.mul_mem (K.mul_mem hκ h3) (K.inv_mem h4)
    rw [show κ * (κ⁻¹ * w * sigmaGL σ κ) * (sigmaGL σ κ)⁻¹ = w by group] at h5
    exact hw h5
  refine ⟨f, hf, fun δ γ h μδ μγ hδ hN hμδ hμγ hmap => ?_, fun γ μγ _ hno _ => ?_⟩
  swap
  · refine quot_zero _ _ _ fun y => h2 _ ?_
    rintro ⟨u, -, hu⟩
    exact hno ⟨incl u, (incl y)⁻¹, by rw [norm_incl, hu, map_mul, map_mul, map_inv, inv_inv]⟩
  have hγE : ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly.Separable := by
    rw [← sep_conj _ h, ← hN]
    exact hδ
  have hγ : IsRegSemisimple γ := (sep_incl γ).mp hγE
  by_cases hex : ∃ u y : GL (Fin n) k, (incl u : GL (Fin n) E) ∈ ball n r ∧ γ = y * u ^ Module.finrank k E * y⁻¹
  swap
  · rw [twOrbIntegralC, orbIntegralC, quot_zero, quot_zero]
    · refine fun y => h2 _ ?_
      rintro ⟨u, hu, e⟩
      exact hex ⟨u, y, hu, by rw [e]; group⟩
    · intro g
      by_contra h0
      obtain ⟨κ, -, u, hu, e⟩ := near hgen hr (hs h0)
      have e1 := congrArg (twNorm (sigmaGL σ) (Module.finrank k E)) e
      rw [← twConj, twNorm_twConj_of_pow_eq_one _ (theta_pow σ), twNorm_twConj_of_pow_eq_one _ (theta_pow σ),
        ← normGL, ← normGL, hN, norm_incl] at e1
      obtain ⟨y, hy⟩ := conjDesc k E n γ (u ^ Module.finrank k E) hγ ⟨κ * g⁻¹ * h, by
        calc _ = κ * (κ⁻¹ * incl (u ^ Module.finrank k E) * κ) * κ⁻¹ := by group
          _ = _ := by rw [← e1]; group⟩
      exact hex ⟨u, y⁻¹, hu, by rw [hy]; group⟩
  obtain ⟨u, y, hu, hγu⟩ := hex
  have hN1 : normGL σ (incl (y * u * y⁻¹) : GL (Fin n) E) = incl γ := by rw [norm_incl, conj_pow, hγu]
  obtain ⟨g, hg⟩ := normInj k E σ hgen n γ hγ δ (incl (y * u * y⁻¹)) ⟨h, hN⟩ ⟨1, by simpa using hN1⟩
  obtain ⟨μ', hμ', hmap'⟩ := haarConj (GL (Fin n) E) _ _ g (mem_twCent_conj (sigmaGL σ) δ g) μδ hμδ
  rw [← twOrbConj k E σ n μE hμE δ g μδ μ' hδ hμδ hμ' hmap' φ hφ]
  have hz : h⁻¹ * g * incl γ = incl γ * (h⁻¹ * g) := by
    have e := hN1
    rw [hg, normGL, twNorm_twConj_of_pow_eq_one _ (theta_pow σ), ← normGL, hN] at e
    calc _ = h⁻¹ * g * (g⁻¹ * (h * incl γ * h⁻¹) * g) := by rw [e]
      _ = _ := by group
  have hpt : (fun x : twCent (sigmaGL σ) δ => g⁻¹ * (x : GL (Fin n) E) * g) =
      fun x : twCent (sigmaGL σ) δ => h⁻¹ * (x : GL (Fin n) E) * h := by
    funext x
    have e := comm_of_sep hγE (Subgroup.mem_centralizer_singleton_iff.mp
      (conj_twCent_mem_centralizer _ (theta_pow σ) hN x.2)) hz
    calc _ = (h⁻¹ * g)⁻¹ * (h⁻¹ * (x : GL (Fin n) E) * h * (h⁻¹ * g)) := by group
      _ = _ := by rw [e]; group
  rw [hpt, hmap] at hmap'
  clear hμ' hpt
  revert μ'
  rw [← hg]
  intro μ' hmap'
  have hT : IsClosed (Subgroup.centralizer ({γ} : Set (GL (Fin n) k)) : Set (GL (Fin n) k)) := by
    have e : (Subgroup.centralizer ({γ} : Set (GL (Fin n) k)) : Set (GL (Fin n) k)) = {x | x * γ = γ * x} :=
      Set.ext fun x => Subgroup.mem_centralizer_singleton_iff
    rw [e]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hinv := (haarComm (GL (Fin n) k) _ hT (fun a ha b hb => comm_of_sep hγ
    (Subgroup.mem_centralizer_singleton_iff.mp ha) (Subgroup.mem_centralizer_singleton_iff.mp hb)) μγ hμγ).2.1
  have hreg : IsTwRegSemisimple σ (incl (y * u * y⁻¹) : GL (Fin n) E) := by
    rw [IsTwRegSemisimple, hN1]
    exact hγE
  obtain ⟨D, hD, hDs⟩ := orbProper k E σ hgen n _ hreg _ hφ.2
  rw [twOrbIntegralC, quotDesc _ _ incl hj μE μk hμE (unimod gLTop E n μE hμE).1 hμk (unimod gLTop k n μk hμk).1 K hKo hKc
    _ _ μ' μγ hT (by rw [cent_eq hgen hr hu y, ← hγu]) hμγ hinv hmap'.symm (fun g => φ (twConj (sigmaGL σ) g (incl (y * u * y⁻¹))))
    (hφ.1.continuous.comp (by unfold twConj; fun_prop))
    (fun s hs g => by rw [twConj_mul_left _ _ hs]) ?_ ⟨D, hD, fun x hx => hDs x (subset_tsupport _ hx)⟩,
    ← quot_const_mul, orbIntegralC]
  · congr 1
    funext x
    have e : (∫ κ in (K : Set (GL (Fin n) E)), φ (twConj (sigmaGL σ) (incl x * κ) (incl (y * u * y⁻¹))) ∂μE) =
        A (incl ((y⁻¹ * x)⁻¹ * u * (y⁻¹ * x))) := by
      simp only [hA, twConj, map_mul, map_inv, sigma_incl, mul_inv_rev, inv_inv, mul_assoc]
    have e' : x⁻¹ * γ * x = ((y⁻¹ * x)⁻¹ * u * (y⁻¹ * x)) ^ Module.finrank k E := by
      have := conj_pow (a := (y⁻¹ * x)⁻¹) (b := u) (i := Module.finrank k E)
      rw [inv_inv] at this
      rw [this, hγu]
      group
    rw [e]
    by_cases hw : (incl ((y⁻¹ * x)⁻¹ * u * (y⁻¹ * x)) : GL (Fin n) E) ∈ ball n r
    · rw [e', h1 _ hw]
    · rw [hA0 _ hw, mul_zero, h2]
      rintro ⟨u', hu', e2⟩
      rw [root_conj hr hu hu' (y := y⁻¹ * x) (by rw [e2, hγu]; group)] at hw
      exact hw hu'
  · intro x hx
    obtain ⟨κ, hκ, u', hu', e⟩ := near hgen hr (hs hx)
    obtain ⟨z, hz⟩ := rigid hgen hr hu hu' (y := y) (y' := 1) (g := x * κ⁻¹) (by
      rw [one_mul, inv_one, mul_one, map_mul (sigmaGL σ), map_inv]
      calc _ = κ * twConj (sigmaGL σ) x (incl (y * u * y⁻¹)) * (sigmaGL σ κ)⁻¹ := by unfold twConj; group
        _ = _ := by rw [e]; group)
    exact ⟨z, κ, hκ, by rw [hz]; group⟩
end UpperTheory.ConvolutionTheory.Loc
