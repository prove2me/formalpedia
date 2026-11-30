-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_integral_carlsonLaplaceKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:50.48402+00:00
-- url     : https://prove2.me/submissions/efdfa7b4-0ef9-4bb3-8739-42244385601d

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
public import Theorems.hex_4f.hex_c3.Thm_DirichletTransform_norm_carlsonLaplaceKernel
public import Theorems.hex_10.hex_ea.Thm_DirichletTransform_integrableOn_carlsonLaplaceKernel_ofReal
public import Theorems.hex_86.hex_d2.Thm_DirichletTransform_continuousOn_carlsonLaplaceKernel
public import Theorems.hex_3e.hex_a3.Thm_DirichletTransform_integrableOn_carlsonLaplaceKernel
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
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane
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
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {a w : ℂ}
    (ha : 0 < a.re) (hw : 0 < w.re) :
    HasDerivAt
      (fun w' => ∫ y : ℝ in Set.Ioi (0 : ℝ),
        (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w'))
      (∫ y : ℝ in Set.Ioi (0 : ℝ),
        -((y : ℂ) * ((y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w)))) w := by
  let r : ℝ := w.re / 2
  let s : Set ℂ := {w' | r < w'.re}
  have hδ : 0 < r := half_pos hw
  have hs : s ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hw)
  let F : ℂ → ℝ → ℂ := fun w' y =>
    (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w')
  let F' : ℂ → ℝ → ℂ := fun w' y =>
    -((y : ℂ) * ((y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w')))
  let bound : ℝ → ℝ := fun y =>
    ‖(y : ℂ) ^ (((a.re : ℂ) + 1) - 1) * exp (-(r * y))‖
  have hF_meas : ∀ᶠ w' in 𝓝 w, AEStronglyMeasurable (F w')
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [isOpen_carlsonRightHalfPlane.eventually_mem hw] with w' hw'
    exact (integrableOn_carlsonLaplaceKernel ha hw').1
  have hinter := integrableOn_carlsonLaplaceKernel_ofReal
      (a := (a.re : ℂ) + 1) (r := r) (add_pos ha zero_lt_one) hδ
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hinter.norm
  have hF'_meas : AEStronglyMeasurable (F' w)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro y hy
    have hypos : 0 < y := hy
    refine ContinuousAt.continuousWithinAt (ContinuousAt.neg (ContinuousAt.mul ?_ ?_))
    · exact continuous_ofReal.continuousAt
    · exact (continuousOn_carlsonLaplaceKernel a w y hy).continuousAt
        (isOpen_Ioi.mem_nhds hypos)
  have hbound : ∀ᵐ y : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ w' ∈ s,
      ‖F' w' y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy w' hw'
    have hypos : 0 < y := hy
    have hle : r ≤ w'.re := le_of_lt hw'
    have hy1 : y * y ^ (a.re - 1) = y ^ a.re := by
      simpa [Real.rpow_one] using (Real.rpow_add hypos 1 (a.re - 1)).symm
    have hre : (((a.re : ℂ) + 1) - 1).re = a.re := by simp
    have hLHS :
        ‖F' w' y‖ = Real.exp (-w'.re * y) * y ^ a.re := by
      unfold F'
      rw [norm_neg, norm_mul, norm_carlsonLaplaceKernel (a := a) (w := w') hypos]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hypos.le]
      calc
        y * (Real.exp (-w'.re * y) * y ^ (a.re - 1)) =
            Real.exp (-w'.re * y) * (y * y ^ (a.re - 1)) := by ring
        _ = Real.exp (-w'.re * y) * y ^ a.re := by rw [hy1]
    have hRHS :
        bound y = Real.exp (-r * y) * y ^ a.re := by
      simp only [bound, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hypos, hre, Complex.norm_exp]
      simp [mul_comm]
    rw [hLHS, hRHS]
    gcongr
  have hdiff : ∀ᵐ y : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ w' ∈ s,
      HasDerivAt (F · y) (F' w' y) w' := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy w' hw'
    have harg : HasDerivAt (fun w'' : ℂ => -(y : ℂ) * w'') (-(y : ℂ)) w' :=
      hasDerivAt_const_mul (-(y : ℂ))
    have hexp : HasDerivAt (fun w'' : ℂ => exp (-(y : ℂ) * w''))
        (exp (-(y : ℂ) * w') * (-(y : ℂ))) w' :=
      (Complex.hasDerivAt_exp _).comp w' harg
    refine (hexp.const_mul ((y : ℂ) ^ (a - 1))).congr_deriv ?_
    simp [F', mul_comm, mul_assoc, mul_neg, neg_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := F) (F' := F') (bound := bound)
      hs hF_meas (integrableOn_carlsonLaplaceKernel ha hw)
      hF'_meas hbound hbound_int hdiff).2
end DirichletTransform
