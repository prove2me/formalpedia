-- Prove2me | solution 2 for GlobalTheory.CovGmin.PrismSpan.exponent_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:26:16.246765+00:00
-- url     : https://prove2.me/submissions/1b7ee678-5934-43f5-8460-e6a8ac83a58b

import Mathlib
import Definitions.hex_a1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThFamMono
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_5c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspForm
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_71.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruence
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodular
import Definitions.hex_76.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaRuleLinearInHarmonicPolynomial
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCoefficientEmbeddingNormLeOfL1Bound
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CovGmin GlobalTheory.CovGmin.PrismSpan
theorem _root_.solution (o L Lb K F R DFr : ℝ) (hF1 : 1 ≤ F) (hR1 : 1 ≤ R) (hL1 : 1 ≤ Lb) (hK1 : 1 ≤ K)
    (hLb : L ≤ 50 * Lb) (hL0 : 0 ≤ L) (hDF0 : 0 ≤ DFr) (hDF : DFr ≤ 2 * F * R * K)
    (ho : o ≤ 391 * (F * R * Lb) ^ 2) : o / 2 + 140 * R * L * DFr ≤ 20000 * (F * R * Lb) ^ 2 * K := by
  have hFR : 1 ≤ F * R := one_le_mul_of_one_le_of_one_le hF1 hR1
  have hFRL : 1 ≤ F * R * Lb := one_le_mul_of_one_le_of_one_le hFR hL1
  have hsq : 1 ≤ (F * R * Lb) ^ 2 := one_le_pow₀ hFRL
  have h1 : o / 2 ≤ 196 * (F * R * Lb) ^ 2 * K := by
    have : (F * R * Lb) ^ 2 ≤ (F * R * Lb) ^ 2 * K := le_mul_of_one_le_right (by positivity) hK1
    linarith
  have h2 : 140 * R * L * DFr ≤ 140 * R * (50 * Lb) * (2 * F * R * K) := by
    have a : R * L ≤ R * (50 * Lb) := mul_le_mul_of_nonneg_left hLb (by linarith)
    have b : R * L * DFr ≤ R * (50 * Lb) * (2 * F * R * K) :=
      mul_le_mul a hDF hDF0 (by positivity)
    nlinarith
  have h3 : 140 * R * (50 * Lb) * (2 * F * R * K) ≤ 14000 * (F * R * Lb) ^ 2 * K := by
    have e : 140 * R * (50 * Lb) * (2 * F * R * K) = 14000 * (F * R ^ 2 * Lb * K) := by ring
    have e2 : 14000 * (F * R * Lb) ^ 2 * K = 14000 * ((F * R ^ 2 * Lb * K) * (F * Lb)) := by ring
    rw [e, e2]
    have hFL : 1 ≤ F * Lb := one_le_mul_of_one_le_of_one_le hF1 hL1
    have : 0 ≤ F * R ^ 2 * Lb * K := by positivity
    nlinarith
  have h4 : 0 ≤ (F * R * Lb) ^ 2 * K := by positivity
  linarith
