-- Prove2me | solution 1 for GlobalTheory.PeakWeight.levi_ball
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:08:02.026513+00:00
-- url     : https://prove2.me/submissions/85dc89d9-90cb-48d1-9f0d-a8583567d907

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallWeightPotentialDensityBoundsStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormsTransportToOrthonormalChartOriginStatement
import Definitions.hex_d7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOriginStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBoundStatement
import Definitions.hex_31.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulusStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallExtendByZeroInvariantStatement
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturationStatement
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantExtensionMeasurableContDiffOnChartStatement
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Theorems.hex_f9.hex_e9.Thm_GlobalTheory_ChartNearOne_nmat_entry_le
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_GramChartNear_gw_sub_jd_le
import Theorems.hex_6a.hex_20.Thm_GlobalTheory_PeakWeight_low_apply
import Theorems.hex_1e.hex_ef.Thm_GlobalTheory_PeakWeight_sum_entries
import Theorems.hex_14.hex_da.Thm_GlobalTheory_T_chartBall_weightPotential_density_bounds
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_T_frobenius_strictLower_comparison_near_identity
import Theorems.hex_8c.hex_96.Thm_GlobalTheory_T_leviForms_transport_to_orthonormal_chart_origin
import Theorems.hex_69.hex_d5.Thm_GlobalTheory_T_upperTriangular_near_unitDiagonal_of_twistedGram_near
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeight
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) {x : Frame X.Ψ r} (hx : IsOrth X x) (hr : 0 < r) {z : V (nd X)}
    (hz : ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2)) (ξ : Fin (nd X) → ℂ) :
    ∃ (x1 : Frame X.Ψ r) (ξ' : Fin (nd X) → ℂ), IsOrth X x1 ∧
      (∀ la : Wt X.Ψ r, leviM X (phla X la) x z ξ = leviM X (phla X la) x1 0 ξ') ∧
      ∑ j, ‖ξ j‖ ^ 2 ≤ 2 * ∑ j, ‖ξ' j‖ ^ 2 := by
  have hzO : z ∈ OmF X x := (GlobalTheory.T.chartBall_weightPotential_density_bounds E r X 0 x z hx hz).1
  obtain ⟨x1, ho, b, hb, hxb⟩ := ortho_holds r X _ hzO
  obtain ⟨ξ', h1, B, hB, hrel⟩ := GlobalTheory.T.leviForms_transport_to_orthonormal_chart_origin E r X x x1 b z ho hzO hb hxb ξ
  refine ⟨x1, ξ', ho, h1, ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ : (r : ℝ) * ‖z‖ ≤ 1 / 100 := by
    rw [le_div_iff₀ (by positivity)] at hz
    nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (sub_nonneg.2 hr1) (by positivity : (0 : ℝ) ≤ r))]
  rw [sum_entries, sum_entries, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  have hu : IsUnit (mat x1 τ).det := isUnit_iff_ne_zero.mpr ((IW.orth_mem_dom X x1 ho) τ).1
  have hm : mat x τ * mat (nmat X z) τ = mat x1 τ * mat b τ := congrFun hxb τ
  have hG : (mat b τ)ᵀ * PoinPf.Jd X * (mat b τ).map (starRingEnd ℂ) = PoinPf.Gw X z τ := by
    have := congrArg (gram τ.1 X.Gm) hm
    rw [FrameDegreeData.gram_mul, FrameDegreeData.gram_mul, hx τ, ho τ] at this
    exact this.symm
  obtain ⟨hd, hoff⟩ := GlobalTheory.T.upperTriangular_near_unitDiagonal_of_twistedGram_near r (fun a => sgn X.p0 a) (mat b τ) ‖z‖
    (fun a => by unfold sgn; split_ifs <;> simp) (norm_nonneg _) hδ (hb τ).2 (fun a c => by
      have := GlobalTheory.GramChartNear.gw_sub_jd_le E r X z τ a c (by linarith)
      rw [← hG] at this
      exact this)
  refine GlobalTheory.T.frobenius_strictLower_comparison_near_identity r ((mat x1 τ)⁻¹ * mat x τ) (mat (nmat X z) τ) (mat b τ) (mat B τ) _ _ ‖z‖
    (norm_nonneg _) hδ (fun a c h => ?_) (fun a => ?_) (fun a c h => ?_) (hb τ).2 hd hoff (hB τ)
    (fun a c h => ?_) (fun a c h => ?_) ?_ ?_
  · simp [mat, nmat, not_lt.2 h.le, h.ne]
  · simp [mat, nmat]
  · have := GlobalTheory.ChartNearOne.nmat_entry_le X z τ a c
    rwa [if_neg h.ne', sub_zero] at this
  · rw [low_apply, dif_neg (not_lt.2 h)]
  · rw [low_apply, dif_neg (not_lt.2 h)]
  · rw [Matrix.mul_assoc, hm, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  · rw [Matrix.mul_assoc, hrel τ, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
