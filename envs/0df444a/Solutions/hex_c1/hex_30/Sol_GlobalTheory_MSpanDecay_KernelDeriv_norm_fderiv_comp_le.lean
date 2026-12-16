-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.KernelDeriv.norm_fderiv_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:40.185513+00:00
-- url     : https://prove2.me/submissions/c0da5efa-9e3a-46e5-bcea-7cf3a82943be

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormToLMulLe
import Definitions.hex_c0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealChartRapidKernelOperator
import Theorems.hex_11.hex_f6.Thm_GlobalTheory_MSpanDecay_KernelDeriv_norm_rmul_le
import Theorems.hex_aa.hex_c4.Thm_GlobalTheory_MSpanDecay_KernelDeriv_norm_toL_le_height
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_MSpanDecay_KernelDeriv_norm_toL_inv_le_height
import Theorems.hex_b4.hex_95.Thm_GlobalTheory_MSpanDecay_KernelDeriv_norm_fderiv_chart_le
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_AdelicU_height_mul_le
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_ae.hex_9c.Thm_GlobalTheory_AutGrowth_SmoothFinite_height_mul_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_38.Thm_GlobalTheory_HCF_ModGrowth_height_mul_le
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_60.hex_d6.Thm_GlobalTheory_MSpanDecay_ColConvGrowth_height_mul_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_f3.Thm_GlobalTheory_SmoothForms_HeightCoset_height_mul_le
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.MSpanDecay GlobalTheory.MSpanDecay.KernelDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.MSpanDecay.KernelDeriv
theorem _root_.solution {G : GA E a → ℂ} (hG : G ∈ Sm E a) (g : GA E a) {C : ℝ} {N : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ z, ‖fderiv ℝ (chart G (g * infGL E a z)) (oneL E a)‖ ≤ C * height z ^ N) {H : ℝ}
    (u z : GL (Fin a) (Cinf E)) (hu : height u ≤ H) :
    ‖(fderiv ℝ (chart G g) (toL (u * z).val)).comp (rmul (toL z.val))‖ ≤
      (a : ℝ) * (a : ℝ) * C * (((a : ℝ) + 1) * H) ^ (N + 1) * height z ^ (N + 2) := by
  have hz := one_le_height z
  have hu1 := one_le_height u
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hv : height (u * z) ≤ ((a : ℝ) + 1) * H * height z := by
    have := ColConvGrowth.height_mul_le u z
    have h2 : ((a : ℝ) + 1) * height u * height z ≤ ((a : ℝ) + 1) * H * height z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by linarith)) (by linarith)
    linarith
  have hv1 := one_le_height (u * z)
  have hD := hC (u * z)
  have hI := norm_toL_inv_le_height (u * z)
  have hF := norm_fderiv_chart_le hG g (u * z)
  have hR : ‖rmul (toL z.val)‖ ≤ (a : ℝ) * height z :=
    (norm_rmul_le _).trans (mul_le_mul_of_nonneg_left (norm_toL_le_height z) ha)
  have hcomp := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (chart G g) (toL (u * z).val)) (rmul (toL z.val))
  have hd0 := norm_nonneg (fderiv ℝ (chart G (g * infGL E a (u * z))) (oneL E a))
  have hr0 := norm_nonneg (rmul (toL z.val))
  generalize height (u * z) = t at hv hv1 hD hI
  generalize ‖fderiv ℝ (chart G (g * infGL E a (u * z))) (oneL E a)‖ = d at hD hF hd0
  generalize ‖toL ((u * z)⁻¹).val‖ = i at hI hF
  generalize ‖fderiv ℝ (chart G g) (toL (u * z).val)‖ = f at hF hcomp
  generalize ‖rmul (toL z.val)‖ = r at hR hcomp hr0
  generalize ‖(fderiv ℝ (chart G g) (toL (u * z).val)).comp (rmul (toL z.val))‖ = c at hcomp ⊢
  generalize height z = h at hz hv hR ⊢
  have hH : 0 ≤ ((a : ℝ) + 1) * H := by nlinarith
  have s1 : f ≤ (a : ℝ) * C * t ^ (N + 1) := by
    have : (a : ℝ) * i * d ≤ (a : ℝ) * t * (C * t ^ N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hI ha) hD hd0 (by positivity)
    calc f ≤ _ := hF
      _ ≤ _ := this
      _ = (a : ℝ) * C * t ^ (N + 1) := by rw [pow_succ]; ring
  have s2 : t ^ (N + 1) ≤ (((a : ℝ) + 1) * H * h) ^ (N + 1) := pow_le_pow_left₀ (by linarith) hv _
  have s3 : f ≤ (a : ℝ) * C * (((a : ℝ) + 1) * H * h) ^ (N + 1) :=
    s1.trans (mul_le_mul_of_nonneg_left s2 (by positivity))
  calc c ≤ f * r := hcomp
    _ ≤ ((a : ℝ) * C * (((a : ℝ) + 1) * H * h) ^ (N + 1)) * ((a : ℝ) * h) :=
        mul_le_mul s3 hR hr0 (by positivity)
    _ = _ := by rw [mul_pow, pow_succ h (N + 1)]; ring
end GlobalTheory.MSpanDecay.KernelDeriv
