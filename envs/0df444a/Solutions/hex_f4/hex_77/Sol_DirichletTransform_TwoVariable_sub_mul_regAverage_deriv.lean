-- Prove2me | solution 1 for DirichletTransform.TwoVariable.sub_mul_regAverage_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:16:15.755456+00:00
-- url     : https://prove2.me/submissions/353d5634-f963-4000-96c8-4dbb285ec224

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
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
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_c7.hex_e5.Thm_DirichletTransform_carlsonDividedDifference_sub
public import Theorems.hex_9f.hex_20.Thm_DirichletTransform_carlsonDividedDifference_zero
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_9c.hex_96.Thm_DirichletTransform_carlsonRepeatedIntegral_succ
public import Theorems.hex_89.hex_2d.Thm_DirichletTransform_carlsonRepeatedIntegral_zero
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane
public import Theorems.hex_b8.hex_fd.Thm_DirichletTransform_newtonBasis_prepend
public import Theorems.hex_be.hex_3a.Thm_DirichletTransform_newtonBasis_snoc
public import Theorems.hex_57.hex_05.Thm_DirichletTransform_newtonBasis_zero
public import Theorems.hex_49.hex_7d.Thm_DirichletTransform_newtonPrecedingNodes_init_castSucc
public import Theorems.hex_aa.hex_c5.Thm_DirichletTransform_newtonPrecedingNodes_last
public import Theorems.hex_05.hex_47.Thm_DirichletTransform_newtonPrefix_init_castSucc
public import Theorems.hex_45.hex_e4.Thm_DirichletTransform_newtonPrefix_last
public import Theorems.hex_af.hex_e8.Thm_DirichletTransform_one_mem_mvRealBetaDomain
public import Theorems.hex_4c.hex_90.Thm_DirichletTransform_regCarlsonDirichletAverage_ofReal
public import Theorems.hex_e6.hex_7b.Thm_DirichletTransform_regCarlsonLSlit_empty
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
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonDividedDifference_zero
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.carlsonRepeatedIntegral_succ
attribute [local simp] DirichletTransform.carlsonRepeatedIntegral_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.newtonBasis_prepend
attribute [local simp] DirichletTransform.newtonBasis_snoc
attribute [local simp] DirichletTransform.newtonBasis_zero
attribute [local simp] DirichletTransform.newtonPrecedingNodes_init_castSucc
attribute [local simp] DirichletTransform.newtonPrecedingNodes_last
attribute [local simp] DirichletTransform.newtonPrefix_init_castSucc
attribute [local simp] DirichletTransform.newtonPrefix_last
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


section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private theorem regAverage_one_one (z : Fin 2 → ℂ) (f : ℂ → ℂ) :
    regCarlsonDirichletAverage (pair 1 1) z f = carlsonUnweightedAverage z f := by
  have heq : pair (1 : ℂ) 1 = fun _ => ((1 : ℝ) : ℂ) := by
    ext i; fin_cases i <;> rfl
  rw [heq, regCarlsonDirichletAverage_ofReal one_mem_mvRealBetaDomain]
  simp [carlsonUnweightedAverage]
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f carlsonRightHalfPlane) (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    (x - y) * regCarlsonDirichletAverage (pair 1 1) (pair x y) (deriv f) = f x - f y := by
  have h := carlsonDividedDifference_sub isOpen_carlsonRightHalfPlane
    convex_carlsonRightHalfPlane hf (Fin.elim0 : Fin 0 → ℂ)
    (by rintro _ ⟨i, _⟩; exact Fin.elim0 i) (hz 0) (hz 1)
  have hp : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℂ) x) y = pair x y := by
    ext i; fin_cases i <;> rfl
  simp only [carlsonDividedDifference_zero] at h
  change f x - f y = (x - y) *
    carlsonDividedDifference 1 f (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℂ) x) y) at h
  have hd : carlsonDividedDifference 1 f (pair x y) =
      regCarlsonDirichletAverage (pair 1 1) (pair x y) (deriv f) := by
    rw [regAverage_one_one]
    simp [carlsonDividedDifference, iteratedDeriv_succ]
  rw [hp, hd] at h
  exact h.symm
end DirichletTransform.TwoVariable
