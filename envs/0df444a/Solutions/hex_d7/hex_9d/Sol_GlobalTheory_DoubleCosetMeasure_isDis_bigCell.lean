-- Prove2me | solution 1 for GlobalTheory.DoubleCosetMeasure.isDis_bigCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:29.798359+00:00
-- url     : https://prove2.me/submissions/416a9d82-0452-4354-a4e5-956d750769a5

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstantStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstantStatement
import Definitions.hex_64.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEq
import Theorems.hex_bb.hex_0b.Thm_GlobalTheory_DoubleCosetMeasure_orbital_eq
import Theorems.hex_09.hex_83.Thm_GlobalTheory_DoubleCosetMeasure_measurableSet_greg
import Theorems.hex_94.hex_bc.Thm_GlobalTheory_DoubleCosetMeasure_bigCell_mem_regular
import Theorems.hex_de.hex_49.Thm_GlobalTheory_DoubleCosetMeasure_measurable_weight
import Theorems.hex_ec.hex_b4.Thm_GlobalTheory_DoubleCosetMeasure_ae_dom
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_9f.hex_ff.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_herm_bigCell
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_meas
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9c.hex_eb.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_big_cell_coordinate_measurable
import Theorems.hex_5c.hex_15.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_engine
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_ff.hex_79.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_embS_meas
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_b9.hex_9d.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_secF_meas
import Theorems.hex_99.hex_4d.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_secF_on
import Theorems.hex_91.hex_04.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_secF_section
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_0e.hex_48.Thm_Formalism_FourierDecayAlt_P_b2_conjInvRaw_proof
import Theorems.hex_1b.hex_10.Thm_Formalism_FourierDecayAlt_P_bruhat_big_cell_factorization
import Theorems.hex_eb.hex_a1.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_haar_exists
import Theorems.hex_81.hex_9c.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_subgroup_closed
import Theorems.hex_f3.hex_63.Thm_Formalism_FourierDecayAlt_P_unipotent_weyl_properties
import Theorems.hex_32.hex_a6.Thm_Formalism_FourierDecayAlt_P_weight_factorization
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_HaarNotions_isHaarOn_iff_groups
import Theorems.hex_0d.hex_7d.Thm_GlobalTheory_T_exists_unique_haarDensity_at_identity
import Theorems.hex_6a.hex_ed.Thm_GlobalTheory_T_haarLie_isHaarOn_unipotentRadical
import Theorems.hex_fd.hex_16.Thm_GlobalTheory_T_lintegral_bigCell_haar_density_constant
import Theorems.hex_8d.hex_61.Thm_GlobalTheory_T_rank_one_unitary_integration_formula_exact_constant
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
attribute [local simp] GlobalTheory.Tube.blk_cc
attribute [local simp] GlobalTheory.Tube.blk_cl
attribute [local simp] GlobalTheory.Tube.blk_lc
attribute [local simp] GlobalTheory.Tube.blk_ll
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.DoubleCosetMeasure
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings
variable {k r : ℕ}
attribute [local fun_prop] In.mulM_meas R1.invM_meas In.sgF_meas
namespace GlobalTheory.DoubleCosetMeasure
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (μG μW μW' : Measure (Mt k r)) (c κ : ℝ), 1 ≤ k → inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → IsSection k r z z' μsec → 0 < c → 0 < κ → IsHaarOn (GG k r) μG → HasDens (GG k r) μG (ENNReal.ofReal c) → IsHaarOn (UWset k r z) μW → μW Set.univ = 1 → IsHaarOn (UWset k r z') μW' → μW' Set.univ = 1 → AEMeasurable (fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) (volume.withDensity fun q => ENNReal.ofReal (bcWeight k r (Tz k r z) (Tz k r z') q)) ∧ IsDis (Greg k r z z') μG (muProd μW (haarLie (Nset k r) (ENNReal.ofReal κ))) (muProd μW' (haarLie (Nset k r) (ENNReal.ofReal κ))) (ENNReal.ofReal (c * 2 ^ (r + 1) * volUn k ^ 2 / volUn (k - 1) / (Tz k r z * Tz k r z') ^ k / κ ^ 2) • (volume.withDensity fun q : (Fin r → ℂ) × ℂ => ENNReal.ofReal (bcWeight k r (Tz k r z) (Tz k r z') q)).map fun q => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) := by
  intro k r z z' μsec μG μW μW' c κ hk hz hz' hT hT' hsec hc hκ hG hd hW hW1 hW' hW1'
  have hWb : B.IsHaarOn (UWset k r z) μW := ((GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μW).2.2 z hz hT hk).1 hW
  have hWb' : B.IsHaarOn (UWset k r z') μW' := ((GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μW').2.2 z' hz' hT' hk).1 hW'
  have hN := GlobalTheory.T.haarLie_isHaarOn_unipotentRadical k r (ENNReal.ofReal κ) (ENNReal.ofReal_pos.2 hκ) ENNReal.ofReal_lt_top
  have hN1 := GlobalTheory.T.haarLie_isHaarOn_unipotentRadical k r 1 one_pos ENNReal.one_lt_top
  have hsm : haarLie (Nset k r) (ENNReal.ofReal κ) = ENNReal.ofReal κ • haarLie (Nset k r) 1 := by
    unfold haarLie; rw [one_smul]
  set μN := haarLie (Nset k r) (ENNReal.ofReal κ) with hμN
  have hNb : B.IsHaarOn (Nset k r) μN := (GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μN).2.1.1 hN
  obtain ⟨μb, hbb⟩ := opposite_weyl_haar_exists k r
  have hcl := opposite_weyl_subgroup_closed k r
  have := R1.haar_sigmaFinite hbb
  have := hW.1
  have := hW'.1
  have := hN.1
  have := hN1.1
  have hb : IsHaarOn (B2.UWb k r) μb := ⟨inferInstance, hbb.ne_zero, hbb.conc, hbb.left⟩
  obtain ⟨cb, hcb, hdb, -⟩ := GlobalTheory.T.exists_unique_haarDensity_at_identity _ (B2.UWb k r) μb
    ⟨hcl.closed, hcl.one_mem, hcl.mul_mem, fun a ha => ⟨hcl.inv_mem a ha, Matrix.mul_nonsing_inv a (hcl.unit a ha)⟩⟩ hb
  have hsec' := R1.secF_section hsec
  have hsmm := R1.secF_meas hsec
  have h1 := GlobalTheory.T.lintegral_bigCell_haar_density_constant k r μG μb c cb hc hcb hG hd hb hdb
  have h2 := GlobalTheory.T.rank_one_unitary_integration_formula_exact_constant k r z z' (R1.secF k r z z' μsec) μb μW μW' cb hk hz hz' hT hT' hsec' hcb hb hdb hW hW1 hW' hW1'
  have hconj := b2_conjInvRaw_proof k r z μN hz hT hNb
  have hconj' := b2_conjInvRaw_proof k r z' μN hz' hT' hNb
  have UF := unipotent_weyl_properties
  have h1' : ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μG =
      ((c / cb * 2 ^ r / κ ^ 2).toNNReal : ℝ≥0∞) * ∫⁻ x : Fin r → ℂ,
      ENNReal.ofReal (B2.cWeight k r x) * ∫⁻ p : (Mt k r × Mt k r) × Mt k r,
        f (B2.mulM (B2.mulM (B2.mulM (B2.invM p.1.1, In.bc1 k r x), p.2), p.1.2)) ∂((μN.prod μN).prod μb) := by
    intro f hf
    rw [h1 f hf, hsm]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, smul_eq_mul]
    have e : ∀ (x : Fin r → ℂ) (I : ℝ≥0∞), ENNReal.ofReal (B2.cWeight k r x) * (ENNReal.ofReal κ * (ENNReal.ofReal κ * I)) =
        ENNReal.ofReal (κ ^ 2) * (ENNReal.ofReal (B2.cWeight k r x) * I) := by
      intro x I
      rw [pow_two, ENNReal.ofReal_mul hκ.le]; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    congr 1
    show _ = ENNReal.ofReal _ * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h2' : ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ m, f m ∂μb =
      ((cb * 2 * volUn k ^ 2 / volUn (k - 1) / (Tz k r z * Tz k r z') ^ k).toNNReal : ℝ≥0∞) * ∫⁻ ζ : ℂ,
      ENNReal.ofReal (B2.zWeight k (Tz k r z) (Tz k r z') ζ) * ∫⁻ p : Mt k r × Mt k r,
        f (B2.mulM (B2.mulM (B2.invM p.1, R1.embF k r (R1.secF k r z z' μsec ζ)), p.2)) ∂(μW.prod μW') := h2
  let ψ : (Fin r → ℂ) × ℂ → Mt k r := fun q => B2.mulM (In.bc1 k r q.1, R1.embF k r (R1.secF k r z z' μsec q.2))
  have hψ : Measurable ψ :=
    In.mulM_meas.comp ((In.big_cell_coordinate_measurable.comp measurable_fst).prodMk ((R1.embS_meas hsmm).comp measurable_snd))
  have hdom := ae_dom (k := k) (r := r) z z'
  have hwm := measurable_weight (k := k) (r := r) (Tz k r z) (Tz k r z')
  set ρ := (volume.withDensity fun q : (Fin r → ℂ) × ℂ => ENNReal.ofReal (bcWeight k r (Tz k r z) (Tz k r z') q)) with hρ
  have hψe : (fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) =ᵐ[ρ] ψ := by
    filter_upwards [hdom] with q hq
    show _ = B2.mulM (In.bc1 k r q.1, R1.embF k r (R1.secF k r z z' μsec q.2))
    rw [R1.secF_on hq.2]
    exact (bruhat_big_cell_factorization k r q.1 (μsec q.2)).1
  have hae : AEMeasurable (fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) ρ :=
    hψ.aemeasurable.congr hψe.symm
  refine ⟨hae, ?_, ?_, ?_⟩
  · let φ : Mt k r → (Fin r → ℂ) × ℂ := fun x =>
      (fun a => x (esI k r a) (eI k r a), herm (Hpk k r) (Matrix.of x *ᵥ z') z)
    have hφ : Measurable φ := by
      refine Continuous.measurable (Continuous.prodMk (continuous_pi fun a => continuous_apply_apply _ _) ?_)
      unfold herm
      exact Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_const
        (Continuous.matrix_mulVec (continuous_id (X := Mat k r)) continuous_const))
    have hid : (φ ∘ fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) =ᵐ[ρ] id := by
      filter_upwards [hdom] with q hq
      refine Prod.ext (funext fun a => ?_) ?_
      · show bigCell k r q.1 (μsec q.2) (esI k r a) (eI k r a) = q.1 a
        unfold bigCell
        rw [dif_pos (show (eI k r a).val < r from a.isLt)]
        exact if_pos rfl
      · show herm (Hpk k r) (bigCell k r q.1 (μsec q.2) *ᵥ z') z = q.2
        rw [BigCellHermitian.herm_bigCell _ _ hz hz', (hsec.2 q.2 hq.2).2]
    have hσ : SigmaFinite (ρ.map fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) := by
      refine SigmaFinite.of_map _ hφ.aemeasurable ?_
      rw [hφ.aemeasurable.map_map_of_aemeasurable hae, Measure.map_congr hid, Measure.map_id, hρ]
      infer_instance
    exact inferInstanceAs (SigmaFinite (Real.toNNReal _ • _))
  · have hms : MeasurableSet {x : Mt k r | Matrix.of x ∉ Greg k r z z'} := (measurableSet_greg z z').compl
    rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hae hms]
    have : ρ ((fun q : (Fin r → ℂ) × ℂ => (Matrix.of.symm (bigCell k r q.1 (μsec q.2)) : Mt k r)) ⁻¹'
        {x : Mt k r | Matrix.of x ∉ Greg k r z z'}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hdom)
      intro q hq h
      exact hq (bigCell_mem_regular hz hz' hsec h.1 h.2)
    rw [this, smul_zero]
  · intro f hf
    have e := In.engine (μG := μG) (μN := μN) (μb := μb) (μW := μW) (μW' := μW') (Tz k r z) (Tz k r z') (In.bc1 k r)
      In.big_cell_coordinate_measurable (fun ζ => R1.embF k r (R1.secF k r z z' μsec ζ)) (R1.embS_meas hsmm) _ _ h1' h2'
      (fun x ζ f hf => In.key UF hWb hWb' hconj hconj' (In.bc1 k r x) _ ((UF k r).2.2 x) f hf) f hf
    have hF : Measurable fun g : Mt k r => ∫⁻ p : B.SS k r, f (In.sgF (p, g)) ∂((μW.prod μN).prod (μW'.prod μN)) := by
      have hm : Measurable fun x : Mt k r × B.SS k r => f (In.sgF (x.2, x.1)) := by fun_prop
      exact hm.lintegral_prod_right'
    simp only [← orbital_eq hWb hWb' hNb hconj hconj' _ f hf]
    rw [e, lintegral_smul_measure, Measure.map_congr hψe, lintegral_map hF hψ, hρ,
      lintegral_withDensity_eq_lintegral_mul _ hwm
        (g := fun a => ∫⁻ p : B.SS k r, f (In.sgF (p, ψ a)) ∂((μW.prod μN).prod (μW'.prod μN))) (hF.comp hψ), smul_eq_mul]
    have v1 : ∀ j, 0 < volUn j := fun j => Finset.prod_pos fun i _ => by have := Real.pi_pos; positivity
    have v2 := v1 k
    have v3 := v1 (k - 1)
    congr 1
    · rw [← Real.toNNReal_mul (by positivity)]
      show ENNReal.ofReal _ = _
      congr 1
      field_simp
      ring
    · refine lintegral_congr fun q => ?_
      rw [← weight_factorization k r]
      rfl
end GlobalTheory.DoubleCosetMeasure
