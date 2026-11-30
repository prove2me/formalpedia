-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:28.546133+00:00
-- url     : https://prove2.me/submissions/5029cae7-9b2e-492b-9460-07b95b732415

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_24.hex_9a.Thm_DirichletTransform_IsRegCarlsonContinuation_tangent_sub
public import Theorems.hex_23.hex_7e.Thm_DirichletTransform_analyticOnNhd_regCarlsonRContinued
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued
public import Theorems.hex_d9.hex_00.Thm_DirichletTransform_regCarlsonDirichletAverage_const_mul
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_02.hex_61.Thm_ProbabilityTheory_dirichletPdfReal_fin_two
public import Theorems.hex_1a.hex_fd.Thm_ProbabilityTheory_dirichletPdf_fin_two
public import Theorems.hex_40.hex_01.Thm_ProbabilityTheory_mem_mvRealBetaDomain_fin_two
public import Theorems.hex_02.hex_5b.Thm_ProbabilityTheory_mem_stdSimplexInterior_fin_two
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_mvRealBeta_fin_two
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] ProbabilityTheory.dirichletPdfReal_fin_two
attribute [local simp] ProbabilityTheory.dirichletPdf_fin_two
attribute [local simp] ProbabilityTheory.mem_mvRealBetaDomain_fin_two
attribute [local simp] ProbabilityTheory.mem_stdSimplexInterior_fin_two
attribute [local simp] ProbabilityTheory.mvRealBeta_fin_two
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι]
namespace DirichletTransform
theorem _root_.solution (a : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    (a - 1) * (z i - z j) * regCarlsonRContinued (-a) z hz b =
      regCarlsonRContinued (1 - a) z hz (b - Pi.single i 1) -
        regCarlsonRContinued (1 - a) z hz (b - Pi.single j 1) := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (1 - a)) carlsonRightHalfPlane := by
    intro w hw
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem
      (carlsonRightHalfPlane_subset_slitPlane hw)] with v hv
    exact differentiableAt_id.cpow_const hv
  have hD : IsRegCarlsonContinuation (deriv (fun w : ℂ => w ^ (1 - a))) z
      (fun c => (1 - a) * regCarlsonRContinued (-a) z hz c) := by
    refine ⟨analyticOnNhd_const.mul (analyticOnNhd_regCarlsonRContinued (-a) hz), ?_⟩
    intro c hc
    dsimp only
    rw [regCarlsonRContinued_eq_integral (-a) hz hc]
    rw [regCarlsonRIntegral, ← regCarlsonDirichletAverage_const_mul]
    apply regDirichletIntegral_congr
    intro u hu
    dsimp only
    rw [Complex.deriv_cpow_const (carlsonAffineForm_mem_slitPlane hz hu)]
    congr 2
    ring
  have h := IsRegCarlsonContinuation.tangent_sub convex_carlsonRightHalfPlane hf
    (Set.range_subset_iff.mpr hz) (isRegCarlsonRContinuation_continued (1 - a) hz) hD b i j
  linear_combination -h
end DirichletTransform
