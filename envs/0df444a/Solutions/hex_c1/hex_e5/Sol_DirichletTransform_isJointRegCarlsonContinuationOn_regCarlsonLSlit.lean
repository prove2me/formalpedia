-- Prove2me | solution 1 for DirichletTransform.isJointRegCarlsonContinuationOn_regCarlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:24:42.36963+00:00
-- url     : https://prove2.me/submissions/918f8e4c-8853-4286-81c7-eae1c075be2b

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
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
public import Theorems.hex_6b.hex_ae.Thm_DirichletTransform_analyticAt_regCarlsonLSlit_comp
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_2c.hex_53.Thm_DirichletTransform_carlsonCauchyKernel_zero
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e2.hex_cf.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_of_convex_seed
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane
public import Theorems.hex_e6.hex_7b.Thm_DirichletTransform_regCarlsonLSlit_empty
public import Theorems.hex_64.hex_04.Thm_DirichletTransform_regCarlsonLSlit_eq_integral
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
attribute [local simp] DirichletTransform.carlsonCauchyKernel_zero
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonLSlit_empty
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
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) :
    IsJointRegCarlsonContinuationOn slitPlane (carlsonLKernel t)
      (fun p : (ι → ℂ) × (ι → ℂ) => regCarlsonLSlit t p.1 p.2) := by
  apply isJointRegCarlsonContinuationOn_of_convex_seed isOpen_slitPlane
    starConvex_one_slitPlane isOpen_carlsonRightHalfPlane convex_carlsonRightHalfPlane
    (show (1 : ℂ) ∈ carlsonRightHalfPlane by simp [carlsonRightHalfPlane])
    carlsonRightHalfPlane_subset_slitPlane (analyticOnNhd_carlsonLKernel t)
  · intro p hp
    exact analyticAt_regCarlsonLSlit_comp analyticAt_const analyticAt_fst analyticAt_snd
      (fun i => hp ⟨i, rfl⟩)
  · intro z hz b hb
    exact regCarlsonLSlit_eq_integral t (fun i => hz ⟨i, rfl⟩) hb
end DirichletTransform
