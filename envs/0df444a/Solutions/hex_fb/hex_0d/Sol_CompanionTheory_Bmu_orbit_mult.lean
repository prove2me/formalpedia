-- Prove2me | solution 1 for CompanionTheory.Bmu.orbit_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T17:16:49.496156+00:00
-- url     : https://prove2.me/submissions/a84ab6dc-182b-40c1-a321-ff6b6cb241c1

import Definitions.hex_09.hex_5d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_ContinuousOnOrbit
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_04.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ThmMOfXi
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem
import Definitions.hex_e3.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDiagExists
import Definitions.hex_63.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DiscreteSeriesUnitarySmoothBasicImports
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c9.hex_85.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_OrbitMult
import Theorems.hex_7a.hex_36.Thm_CompanionTheory_Bmu_CWLin_comp_sigma
import Theorems.hex_9d.hex_f8.Thm_CompanionTheory_Bmu_CWLin_continuousOn_orbit
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_cb.hex_51.Thm_Formalism_QuantumDeterminants_unitary_weyl_normal_holds
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_smul
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_0b.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_of_haarOn
import Theorems.hex_18.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_measurable_lmul_mt
import Theorems.hex_4e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_sigmaFinite_of_haarOn
import Theorems.hex_f8.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_uw_inv
import Theorems.hex_20.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_aesm_of_contOn
import Theorems.hex_d5.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_isUnit_of_uh
import Theorems.hex_1f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_aesm_of_contOn
import Theorems.hex_02.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_aesm_of_contOn
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gnInt_of
import Theorems.hex_04.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_isUnit_of_uh
import Theorems.hex_83.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_uw_inv
import Theorems.hex_04.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_integrable
import Theorems.hex_27.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_multiplicity_one_hypotheses_hold
import Theorems.hex_14.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stMFix
import Theorems.hex_56.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stSchurG
import Theorems.hex_3b.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_continuous_conj
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix MeasureTheory Formalism.FourierDecayAlt Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 CompanionTheory.D.Upq.Sm
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.Bmu
namespace CompanionTheory.Bmu
theorem _root_.solution (hCL : CutLim) (hAd : DsAd) (hF : Factor) {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (D : B.RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D)
    (hS : SqIntG D X) (ha : aM k r ≤ X.a) (hU : URep (Hpk k r) X.σ) (hw : IsSm (UH (Hpk k r)) X.σ X.w)
    (hdec : ∀ v, IsSm (UH (Hpk k r)) X.σ v → ∃ C : ℝ, ∀ x ∈ B.GV k r, ‖⟪v, X.σ x X.w⟫_ℂ‖ ≤ C * B.gN x ^ (-X.a))
    {l : X.Hs → Wp} (hl : IsMultOneMap D X l) {Bm : X.Hs → Wp} (hB : CWLin (Hpk k r) X.σ Bm)
    (heq : ∀ h ∈ UWset k r D.z, ∀ m ∈ Nset k r, ∀ v, IsSm (UH (Hpk k r)) X.σ v →
      Bm (X.σ (h * m) v) = psi k r D.z cStd m • D.π h (Bm v))
    (hbd : ∃ K : ℝ, ∀ g ∈ UH (Hpk k r), ‖Bm (X.σ g X.w)‖ ≤ K) :
    ∃ c : ℂ, ∀ x ∈ UH (Hpk k r), Bm (X.σ x X.w) = c • l (X.σ x X.w) := by
  obtain ⟨d, hd⟩ := stSchurG k r Wp D X hD hS
  obtain ⟨K, hK⟩ := hbd
  have hae := BeEquiv.ae_mem_of_haarOn D.haarG
  have hAB : B.AB k r ≤ X.a := by
    refine (le_trans ?_ ha)
    have h1 : (1 : ℝ) ≤ r + 1 := by have := Nat.cast_nonneg (α := ℝ) r; linarith
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hn : (1 : ℝ) ≤ nR k r := by unfold nR; exact_mod_cast (by omega : 1 ≤ 2 * r + k + 1)
    have h4 : B.AB k r ≤ nR k r ^ 2 + 1 := by
      unfold B.AB nR
      push_cast
      nlinarith [sq_nonneg ((k : ℝ) + r - (r + 1))]
    have h5 : nR k r ^ 2 ≤ nR k r ^ 3 := pow_le_pow_right₀ hn (by norm_num)
    have h6 := one_le_pow₀ (n := 3) hn
    unfold aM
    linarith
  have hGN := TopH.gN_integrable D (SquareIntegrabilityOnOrbit.gnInt_of multiplicity_one_hypotheses_hold) hAB
  have hcont := hB.continuousOn_orbit hF hU hw
  have hWm := SquareIntegrabilityOnOrbit.aesm_of_contOn multiplicity_one_hypotheses_hold D (f := fun g => Bm (X.σ g X.w)) hcont
  obtain ⟨c, hc⟩ := stMFix multiplicity_one_hypotheses_hold k r Wp D X hD hS ha l hl d hd (fun g => Bm (X.σ g X.w)) hWm
    (fun h hh m hm x hx => by
      have hi := WeylGroupFacts.uw_inv hh
      obtain ⟨hn, he⟩ := unitary_weyl_normal_holds k r D.z D.z_mem h⁻¹ hi m hm
      have hu := WeylGroupFacts.isUnit_of_uh hh.1
      rw [Matrix.nonsing_inv_nonsing_inv _ hu] at hn he
      have e : m * h * x = h * (h⁻¹ * m * h) * x := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
      show Bm (X.σ (m * h * x) X.w) = psi k r D.z cStd m • D.π h (Bm (X.σ x X.w))
      rw [e, hU.rep.apply_mul (hU.rep.mul_mem _ hh.1 _ hn.1) hx, heq h hh _ hn _ (hw.apply hU.rep hx)]
      unfold psi
      rw [he])
    (fun x hx => by
      have hxi : x⁻¹ ∈ B.GV k r := (hU.grp.2.2.2 x hx).1
      have hmp : MeasurePreserving (lmulM x⁻¹) D.μG D.μG :=
        ⟨BeEquiv.measurable_lmul_mt x⁻¹, D.haarG.left x⁻¹ hxi⟩
      have h1 : Integrable (fun y : Mt k r => B.gN (x⁻¹ * Matrix.of y) ^ (-X.a)) D.μG :=
        hmp.integrable_comp_of_integrable hGN
      refine (h1.mul_const K).mono' (h1.aestronglyMeasurable.mul hWm.norm) ?_
      filter_upwards [hae] with y hy
      have h0 : 0 ≤ B.gN (x⁻¹ * Matrix.of y) ^ (-X.a) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
      rw [Real.norm_of_nonneg (mul_nonneg h0 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hK _ hy) h0)
  have hμ : PI.IsHaarOnM (UH (Hpk k r)) D.μG :=
    ⟨BeEquiv.sigmaFinite_of_haarOn D.haarG, D.haarG.ne_zero, D.haarG.conc, D.haarG.left⟩
  have hσc : ContinuousOn (fun g => X.σ g X.w) (B.GV k r) := X.rep.2.2 X.w
  have hint : ∀ v, IsSm (UH (Hpk k r)) X.σ v →
      Integrable (fun y : Mt k r => ⟪v, X.σ (Matrix.of y) X.w⟫_ℂ) D.μG := by
    intro v hv
    obtain ⟨C, hC⟩ := hdec v hv
    refine (hGN.const_mul C).mono' (SquareIntegrabilityOnOrbit.aesm_of_contOn multiplicity_one_hypotheses_hold D (f := fun g => ⟪v, X.σ g X.w⟫_ℂ)
      ((innerSL ℂ v).continuous.comp_continuousOn hσc)) ?_
    filter_upwards [hae] with y hy
    exact hC _ hy
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.1.ne'
  have hrep : ∀ v, IsSm (UH (Hpk k r)) X.σ v →
      ∫ y : Mt k r, conj ⟪v, X.σ (Matrix.of y) X.w⟫_ℂ • X.σ (Matrix.of y) X.w ∂D.μG = (d : ℂ)⁻¹ • v := by
    intro v hv
    have hi : Integrable (fun y : Mt k r => conj ⟪v, X.σ (Matrix.of y) X.w⟫_ℂ • X.σ (Matrix.of y) X.w) D.μG := by
      refine (hint v hv).norm.mono' (SquareIntegrabilityOnOrbit.aesm_of_contOn multiplicity_one_hypotheses_hold D
        (f := fun g => conj ⟪v, X.σ g X.w⟫_ℂ • X.σ g X.w)
        ((Complex.continuous_conj.comp_continuousOn ((innerSL ℂ v).continuous.comp_continuousOn hσc)).smul hσc)) ?_
      filter_upwards [hae] with y hy
      rw [norm_smul, hU.iso _ hy, X.w_norm, mul_one, Complex.norm_conj]
    refine ext_inner_left ℂ fun ξ => ?_
    rw [← integral_inner hi, inner_smul_right]
    have h := (hd.2 X.w ξ X.w v).2
    rw [inner_self_eq_norm_sq_to_K, X.w_norm] at h
    simp only [inner_smul_right]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans ?_)
    · simp only [mc, Complex.star_def]
      ring
    · simp [div_eq_inv_mul]
  refine ⟨c, fun x hx => ?_⟩
  have hBx := hB.comp_sigma hAd hU hx
  have hlim := hCL _ _ X.Hs X.σ hU Wp _ hBx D.μG hμ X.w hw hint _ hrep
    ⟨K, fun g hg => by rw [← hU.rep.apply_mul hx hg]; exact hK _ (hU.rep.mul_mem _ hx _ hg)⟩ X.w hw
  rw [← hc x hx]
  have e1 : Bm (X.σ x X.w) = (d : ℂ) • ((d : ℂ)⁻¹ • Bm (X.σ x X.w)) := by
    rw [smul_smul, mul_inv_cancel₀ hd0, one_smul]
  rw [e1, hlim, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hU.rep.apply_mul hx hy, smul_smul]
  rfl
end CompanionTheory.Bmu
