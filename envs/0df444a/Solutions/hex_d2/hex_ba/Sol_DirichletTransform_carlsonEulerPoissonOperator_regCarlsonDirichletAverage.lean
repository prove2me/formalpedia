-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_regCarlsonDirichletAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:58:05.908569+00:00
-- url     : https://prove2.me/submissions/61c95c99-f8d5-4e7b-96c9-fb46ff413ab4

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Theorems.hex_30.hex_63.Thm_DirichletTransform_regCarlsonDirichletAverage_tangent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_b6.hex_f9.Thm_DirichletTransform_carlsonIteratedPartialDeriv_regCarlsonDirichletAverage
public import Theorems.hex_86.hex_81.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_92.hex_05.Thm_DirichletTransform_mul_regDirichletIntegral_addDirichletUnit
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
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) :
    carlsonEulerPoissonOperator i j b z
      (fun w => regCarlsonDirichletAverage b w f) = 0 := by
  by_cases hij : i = j
  · subst j
    exact carlsonEulerPoissonOperator_self i b z _
  have hbj := addDirichletUnit_mem_mvBetaConvergent hb j
  have hsecond : carlsonPartialDeriv i
      (carlsonPartialDeriv j (fun w => regCarlsonDirichletAverage b w f)) z =
      b i * b j * regCarlsonDirichletAverage (addDirichletUnit (addDirichletUnit b j) i)
        z (deriv (deriv f)) := by
    have H := carlsonIteratedPartialDeriv_regCarlsonDirichletAverage hΩopen hΩconv hf hb hz [i, j]
    simp only [carlsonIteratedPartialDeriv, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.length_cons, List.length_nil, iteratedDeriv_succ,
      iteratedDeriv_zero] at H
    rw [H]
    calc
      _ = regDirichletIntegral b (fun u => (u j : ℂ) *
          ((u i : ℂ) * deriv (deriv f) (carlsonAffineForm z u))) := by
        congr 1
        funext u
        ring
      _ = b j * regDirichletIntegral (addDirichletUnit b j)
          (fun u => (u i : ℂ) * deriv (deriv f) (carlsonAffineForm z u)) :=
        (mul_regDirichletIntegral_addDirichletUnit hb j _).symm
      _ = b j * (addDirichletUnit b j i *
          regCarlsonDirichletAverage (addDirichletUnit (addDirichletUnit b j) i)
            z (deriv (deriv f))) := by
        rw [← mul_regDirichletIntegral_addDirichletUnit hbj i]
        rfl
      _ = _ := by simp [addDirichletUnit, hij]; ring
  rw [carlsonEulerPoissonOperator, hsecond,
    carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd hΩopen hΩconv hf hb hz j,
    carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd hΩopen hΩconv hf hb hz i]
  have H := regCarlsonDirichletAverage_tangent hΩconv hf.deriv hb hz i j hij
  linear_combination b i * b j * H
end DirichletTransform
