-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:36.797283+00:00
-- url     : https://prove2.me/submissions/1d1ce05b-c98d-415d-ae17-5d3f28afe374

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_1f.hex_bb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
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
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_6f.hex_af.Thm_ProbabilityTheory_analyticOnNhd_prod_invGamma
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
public import Theorems.hex_b7.hex_81.Thm_ProbabilityTheory_regDirichletIntegral_eq_prod_invGamma_mul
public import Theorems.hex_21.hex_4e.Thm_SeveralComplexVariables_analyticOnNhd_of_separately_analytic_locally_bounded
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem locallyBounded_regCarlsonRIntegral_exponent_parameters
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (p : Option ι → ℂ)
    (hp : (fun i => p (some i)) ∈ mvBetaConvergent) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝 p,
      ‖regCarlsonRIntegral (q none) (fun i => q (some i)) z‖ ≤ M := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let _ := hι
    exact ⟨0, Eventually.of_forall (fun q => by
      simp [regCarlsonRIntegral, regCarlsonDirichletAverage, regDirichletIntegral, stdSimplexMeasure_empty])⟩
  | inr hι =>
    let _ := hι
    let K := Convexity.StdSimplex.coordinateSet ℝ ι
    let μ := stdSimplexMeasure.restrict K
    have hpow : ContinuousOn (fun v : ℂ × (ι → ℝ) => carlsonAffineForm z v.2 ^ v.1)
        (Metric.closedBall (p none) 1 ×ˢ K) :=
      ((continuous_carlsonAffineForm z).comp continuous_snd).continuousOn.cpow
        continuous_fst.continuousOn (fun v hv => carlsonAffineForm_mem_slitPlane hz hv.2)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (p none) 1).prod
      (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)).bddAbove_image hpow.norm
    let a : ι → ℂ := fun i => ((p (some i)).re / 2 : ℝ)
    have ha : a ∈ mvBetaConvergent := fun i => by simpa [a] using half_pos (hp i)
    have hevent : ∀ᶠ q in 𝓝 p,
        (∀ i, (a i).re < (q (some i)).re) ∧ dist (q none) (p none) < 1 := by
      apply Eventually.and
      · apply eventually_all.mpr
        intro i
        apply (isOpen_lt continuous_const
          (Complex.continuous_re.comp (continuous_apply (some i)))).eventually_mem
        simpa [a] using half_lt_self (hp i)
      · have hcoord : Continuous (fun q : Option ι → ℂ => q none) := continuous_apply none
        have hdist : ContinuousAt (fun q : Option ι → ℂ => dist (q none) (p none)) p :=
          (hcoord.dist continuous_const).continuousAt
        exact hdist.eventually_lt_const (by simp)
    let F := fun (q : Option ι → ℂ) (u : ι → ℝ) =>
      (∏ i, (u i : ℂ) ^ (q (some i) - 1)) * carlsonAffineForm z u ^ q none
    let D : ℝ := ∫ u, ‖∏ i, (u i : ℂ) ^ (a i - 1)‖ * max C 0 ∂μ
    have hD : ∀ᶠ q in 𝓝 p, ‖∫ u, F q u ∂μ‖ ≤ D := by
      filter_upwards [hevent] with q hq
      apply norm_integral_le_of_norm_le ((integrableOn_mvBetaMonomial a ha).norm.mul_const _)
      filter_upwards [self_mem_ae_restrict (μ := stdSimplexMeasure)
        (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet, ae_zero_lt_of_mem_stdSimplex (ι := ι)] with u hu hupos
      have hm : ‖∏ i, (u i : ℂ) ^ (q (some i) - 1)‖ ≤ ‖∏ i, (u i : ℂ) ^ (a i - 1)‖ := by
        simp only [norm_prod]
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_cpow_eq_rpow_re_of_pos (hupos i), norm_cpow_eq_rpow_re_of_pos (hupos i)]
        apply Real.rpow_le_rpow_of_exponent_ge (hupos i)
          ((Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans_eq hu.2)
        simpa only [sub_re, one_re] using sub_le_sub_right (hq.1 i).le 1
      have hf : ‖carlsonAffineForm z u ^ q none‖ ≤ max C 0 :=
        (hC (mem_image_of_mem _ (show (q none, u) ∈
          Metric.closedBall (p none) 1 ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι from
            ⟨Metric.mem_closedBall.mpr hq.2.le, hu⟩))).trans (le_max_left _ _)
      exact (norm_mul _ _).trans_le (mul_le_mul hm hf (norm_nonneg _) (norm_nonneg _))
    let B : ℝ := ‖∏ i, (Gamma (p (some i)))⁻¹‖ + 1
    have hproj : ContinuousAt (fun q : Option ι → ℂ => fun i => q (some i)) p :=
      continuousAt_pi.mpr fun i => (continuous_apply (some i)).continuousAt
    have hB := ((analyticOnNhd_prod_invGamma _ (mem_univ _)).continuousAt.comp hproj).norm.eventually_lt_const
      (lt_add_one ‖∏ i, (Gamma (p (some i)))⁻¹‖)
    refine ⟨B * max D 0, ?_⟩
    filter_upwards [hB, hD] with q hq hqD
    rw [regCarlsonRIntegral, regCarlsonDirichletAverage, regDirichletIntegral_eq_prod_invGamma_mul, norm_mul]
    exact mul_le_mul hq.le (hqD.trans (le_max_left _ _)) (norm_nonneg _) (by dsimp [B]; positivity)
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonRIntegral (p none) (fun i => p (some i)) z)
      {p | (fun i => p (some i)) ∈ mvBetaConvergent} := by
  apply SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded
    (isOpen_mvBetaConvergent.preimage (by fun_prop))
  · intro p hp k
    cases k with
    | none =>
      have H := analyticOnNhd_regCarlsonRIntegral_exponent hp hz (p none) (mem_univ _)
      simpa only [Function.update_self, Function.update_of_ne (Option.some_ne_none _)] using H
    | some i =>
      have hcont : ContinuousOn (fun u => carlsonAffineForm z u ^ p none) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
        (continuous_carlsonAffineForm z).continuousOn.cpow_const
          (fun _ hu => carlsonAffineForm_mem_slitPlane hz hu)
      have H := (isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
        (regDirichletIntegral_analyticOn hcont)).analyticAt_update hp i
      change AnalyticAt ℂ (fun w => regCarlsonRIntegral (p none)
        (Function.update (fun j => p (some j)) i w) z) (p (some i)) at H
      have hup (v : ι → ℂ) (w : ℂ) : Function.update v i w = fun j => if j = i then w else v j := by
        ext j
        simp only [Function.update_apply]
      simpa only [hup, Function.update_apply, Option.some.injEq, reduceCtorEq, if_false] using! H
  · exact fun p hp => locallyBounded_regCarlsonRIntegral_exponent_parameters hz p hp
end DirichletTransform
