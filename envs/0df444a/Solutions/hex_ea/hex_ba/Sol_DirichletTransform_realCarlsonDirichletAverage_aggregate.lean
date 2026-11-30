-- Prove2me | solution 1 for DirichletTransform.realCarlsonDirichletAverage_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:15:18.010136+00:00
-- url     : https://prove2.me/submissions/7d5aaefc-f81c-42f9-a9f1-d349a483192c

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_0e.hex_a7.Def_Dirichlet_Moments
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Theorems.hex_83.hex_6b.Thm_DirichletTransform_carlsonAffineForm_aggregate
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_2e.hex_f4.Thm_ProbabilityTheory_continuous_stdSimplexAggregate
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
public import Theorems.hex_02.hex_61.Thm_ProbabilityTheory_dirichletPdfReal_fin_two
public import Theorems.hex_1a.hex_fd.Thm_ProbabilityTheory_dirichletPdf_fin_two
public import Theorems.hex_9b.hex_b9.Thm_ProbabilityTheory_measurePreserving_stdSimplexAggregate_dirichletMeasure
public import Theorems.hex_40.hex_01.Thm_ProbabilityTheory_mem_mvRealBetaDomain_fin_two
public import Theorems.hex_02.hex_5b.Thm_ProbabilityTheory_mem_stdSimplexInterior_fin_two
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_mvRealBeta_fin_two
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_0f.hex_9d.Thm_continuous_stdSimplexAggregate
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
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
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
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution {q : ι → κ} (hq : Function.Surjective q)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : κ → ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ κ)) :
    realCarlsonDirichletAverage b (z ∘ q) f =
      realCarlsonDirichletAverage (stdSimplexAggregate q b) z f := by
  have hmap := (measurePreserving_stdSimplexAggregate_dirichletMeasure hq hb).map_eq
  have hm : AEStronglyMeasurable (fun u => f (carlsonAffineForm z u))
      (dirichletMeasure (stdSimplexAggregate q b)) := by
    rw [← dirichletMeasure_restrict]
    exact hf.aestronglyMeasurable (Convexity.StdSimplex.isClosed_coordinateSet ℝ κ).measurableSet
  unfold realCarlsonDirichletAverage
  rw [← hmap, integral_map (_root_.continuous_stdSimplexAggregate q).measurable.aemeasurable
    (by rwa [hmap])]
  simp only [carlsonAffineForm_aggregate]
end DirichletTransform
