-- Prove2me | solution 1 for GlobalTheory.CompactDualQuot.tendsto_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:42.616559+00:00
-- url     : https://prove2.me/submissions/bc8cba55-8b02-4faa-94d4-b9a22bc83a5c

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
import Definitions.hex_e7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasureStatement
import Definitions.hex_95.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinatesStatement
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentGStatement
import Definitions.hex_8d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVectorStatement
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadricStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Definitions.hex_60.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliserStatement
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_24.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizerStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTraStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlockStatement
import Definitions.hex_77.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProofStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCompactMatrixEntryAbsSumSublevel
import Theorems.hex_3b.hex_ed.Thm_GlobalTheory_CompactDualQuot_tanBall_props
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9d.hex_36.Thm_GlobalTheory_CompactDualQuot_continuous_ptGauge
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_39.hex_b4.Thm_GlobalTheory_T_hermitianNormFibreMeasure_eq_polar_coordinates
import Theorems.hex_db.hex_ba.Thm_GlobalTheory_T_quadricPointGauge_polarCoordinates_compare_tangentGauge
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some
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
open GlobalTheory GlobalTheory.CompactDualQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.CompactDualQuot
theorem _root_.solution (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (he : SignCompat e)
    {fib : ℝ → Measure (Sp P Q)} (hf : IsDxDq fib) :
    Tendsto (fun r : ℝ => fib (sg (e none)) {y | ptGauge e y < r} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanGauge x < r}) (𝓝[>] 0)
      (𝓝 ((2 : ℝ≥0∞) ^ (P' + Q'))) := by
  refine tendsto_div_of_squeeze (F := fun r => (2 : ℝ≥0∞) ^ (P' + Q') *
    (volume : Measure (ℝ × Sp P' Q')) {x | tanGauge x < r}) (by simp) tanBall_props.1 ?_
    fun t ht => ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mul_div_assoc, ENNReal.div_self (tanBall_props.2 r hr).1 (tanBall_props.2 r hr).2, mul_one]
  · filter_upwards [GlobalTheory.T.quadricPointGauge_polarCoordinates_compare_tangentGauge P Q P' Q' e t ht, Ioo_mem_nhdsGT one_pos] with r hr hr1
    rw [GlobalTheory.T.hermitianNormFibreMeasure_eq_polar_coordinates P Q P' Q' e he fib hf _
      (isOpen_lt (continuous_ptGauge e) continuous_const).measurableSet fun y hy h0 => ?_]
    · refine ⟨mul_le_mul_right (measure_mono fun u hu => ?_) _,
        mul_le_mul_right (measure_mono fun u hu => (hr u hu.1).2 hu.2) _⟩
      have h1 : u.1 ∈ Set.Ioo (-Real.pi) Real.pi := by
        have h2 : |u.1| + 2 * ∑ i, ‖u.2 i‖ < t⁻¹ * r := hu
        have h3 : 0 ≤ ∑ i, ‖u.2 i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h4 : t⁻¹ * r ≤ 1 :=
          mul_le_one₀ (inv_le_one_of_one_le₀ ht.le) hr1.1.le hr1.2.le
        have h5 := Real.pi_gt_three
        exact abs_lt.1 (by linarith)
      exact ⟨h1, (hr u h1).1 hu⟩
    · have h2 : ‖y (e none) - 1‖ + 2 * ∑ i, ‖y (e (some i))‖ < r := hy
      have h3 : 0 ≤ ∑ i, ‖y (e (some i))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [h0, zero_sub, norm_neg, norm_one] at h2
      linarith [hr1.2]
end GlobalTheory.CompactDualQuot
