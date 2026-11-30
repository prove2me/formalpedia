-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreChartAbsIntegrable_proof_3e86c8cb45b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:13.130503+00:00
-- url     : https://prove2.me/submissions/178528cd-1614-4034-bd52-be57c000bfbb

import Mathlib
import Definitions.hex_74.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartAbsIntegrable
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_2e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsPosDensMeasurable
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_4c.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartAbsIntegrable
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_e0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_PtsPosDens_aestronglyMeasurable_47b600fa3ffa
import Theorems.hex_d5.hex_53.Thm_P2M_GroundTheory_Heights__Heights_PtsPosDens_exists_bound_208a4b055f2a
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_9c.hex_58.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_ringKrullDim_of_isFiniteProjection_d64b99b5e2d4
import Theorems.hex_bb.hex_94.Thm_P2M_GroundTheory_Heights__Heights_chartAbsDens_nonneg_5c6d71b76cc7
import Theorems.hex_e3.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_chartLift_blockNonzero_4a49d0f77c5b
import Theorems.hex_e4.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_chartWeight_of_coord_6d29224d3334
import Theorems.hex_44.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_chart_coord_eq_one_2829753f3694
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b
import Theorems.hex_bb.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_measurable_chartWeight_053ad593250d
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_92.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_le_mul_0df1d0f6a4b5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm)
open ComplexSets Matrix
namespace GroundTheory.Heights₂.Heights
namespace SegreChartAbsIntegrable
theorem _root_.solution (h₁ : SliceMassFinite.Statement)
    (h₂ : SegreChartSheetCompare.Statement) : SegreChartAbsIntegrable.Statement := by
  intro K _ _ ι _ P e m σ i L g _ hL hg J hJ A hA
  obtain ⟨M, hM⟩ := PtsPosDens.exists_bound hg
  obtain ⟨C, hC⟩ := h₂ K ι P e m σ i L hL
  have hJmin := mem_segreChartComponents.1 hJ
  have hℓ : linForm (Pi.single (σ.symm i) (1 : ℂ)) - 1 ∈ J := by
    rw [linForm_single]
    refine hJmin.1.2 ?_
    rw [segreChartIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨z, -, hzi, rfl⟩
    simp [hzi]
  have hInt := h₁ m e (HermNorm.std m) J (Pi.single (σ.symm i) 1) A hJmin.1.1 hℓ
    (VarIntAdd.ringKrullDim_of_isFiniteProjection hA) hA
  set c : ℝ := max M 0 * max C 0 with hc
  have hmeas : Measurable (chartAbsDens J A (chartWeight σ i g) (chartPot σ i L)) :=
    SheetSumMeasurable.measurable_sheetSum hA (fun a b => |a * b|)
      ((continuous_mul.comp continuous_id).abs.measurable) (measurable_chartWeight σ i hg) _
  refine (hInt.const_mul c).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (chartAbsDens_nonneg _ _ _ _ _)]
  refine sheetSum_le_mul (IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA y) c _ _ fun x hx s hs => ?_
  obtain ⟨hxJ, rfl⟩ := hx
  have hx1 : x (σ.symm i) = 1 := chart_coord_eq_one hJ hxJ
  have hG : |chartWeight σ i g x| ≤ max M 0 := by
    rw [chartWeight_of_coord g hx1]
    exact (hM _ (chartLift_blockNonzero σ i hx1)).trans (le_max_left _ _)
  have hD := hC J hJ A x s hxJ hs
  rw [abs_mul, one_mul, hc, mul_assoc]
  exact mul_le_mul hG (hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    (abs_nonneg _) (le_max_right _ _)
end SegreChartAbsIntegrable
end GroundTheory.Heights₂.Heights
