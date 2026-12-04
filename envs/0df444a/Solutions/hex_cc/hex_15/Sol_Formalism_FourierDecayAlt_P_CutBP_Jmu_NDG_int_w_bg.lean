-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.int_w_bg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:39:58.734479+00:00
-- url     : https://prove2.me/submissions/654c44b0-e802-4d62-b84f-bb2c820818be

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Theorems.hex_f8.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_norm_bxi
import Theorems.hex_7a.hex_68.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_measurable_bxi
import Theorems.hex_9a.hex_8c.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_om_mul_om
import Theorems.hex_cc.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_test_integrable
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_c7.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_integrable
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution {la la' : X → ℝ} (hl : Measurable la) (hl' : Measurable la') [SFinite μ] {Φ : X → ℂ}
    (hΦ : Integrable Φ μ) {w₁ w₂ : ℝ → ℝ} (h₁ : IsTest w₁) (h₂ : IsTest w₂) :
    ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * bg μ la la' Φ τ =
      ∫ p, om w₁ (la p) * om w₂ (-la' p) * Φ p ∂μ := by
  have hW : Integrable (fun τ : ℝ × ℝ => w₁ τ.1 * w₂ τ.2) := by
    rw [Measure.volume_eq_prod]; exact (test_integrable h₁).mul_prod (test_integrable h₂)
  have hc₁ := h₁.1.continuous
  have hc₂ := h₂.1.continuous
  have hint : Integrable (Function.uncurry fun (τ : ℝ × ℝ) (p : X) =>
      ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (bxi la la' τ p * Φ p)) ((volume : Measure (ℝ × ℝ)).prod μ) := by
    refine Integrable.mono' (hW.norm.mul_prod hΦ.norm) ?_ (Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ hΦ.aestronglyMeasurable.comp_snd)
      · exact (Complex.measurable_ofReal.comp ((hc₁.measurable.comp (measurable_fst.comp measurable_fst)).mul
          (hc₂.measurable.comp (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
      · exact (measurable_bxi hl hl').aestronglyMeasurable
    · show ‖((w₁ z.1.1 * w₂ z.1.2 : ℝ) : ℂ) * (bxi la la' z.1 z.2 * Φ z.2)‖ ≤ ‖w₁ z.1.1 * w₂ z.1.2‖ * ‖Φ z.2‖
      rw [norm_mul, norm_mul, norm_bxi, one_mul, Complex.norm_real]
  unfold bg
  have e1 : ∀ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * ∫ p, bxi la la' τ p * Φ p ∂μ =
      ∫ p, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (bxi la la' τ p * Φ p) ∂μ := fun τ => (integral_const_mul _ _).symm
  rw [integral_congr_ae (Eventually.of_forall e1), integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e2 : ∀ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (bxi la la' τ p * Φ p) =
      ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((τ.1 * la p - τ.2 * la' p : ℝ) : ℂ)) * Φ p :=
    fun τ => by rw [bxi, mul_assoc]
  show ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (bxi la la' τ p * Φ p) = om w₁ (la p) * om w₂ (-la' p) * Φ p
  rw [integral_congr_ae (Eventually.of_forall e2), integral_mul_const, om_mul_om]
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
