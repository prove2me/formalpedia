-- Prove2me | solution 1 for DirichletTransform.hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:30.760337+00:00
-- url     : https://prove2.me/submissions/12ad6e91-9bb5-4695-8166-482110a36562

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_7d.hex_8c.Thm_DirichletTransform_exists_summable_norm_carlsonTaylor_bounded_variables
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


section
open Complex Set
open scoped Classical Topology NNReal ENNReal
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma exists_taylor_geometric_bound {A : ℂ} {R r : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q * r < 1 ∧
      ∀ n, ‖iteratedDeriv n f A / n.factorial‖ ≤ C * q ^ n := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans_lt hrs
  let s' : ℝ≥0 := ⟨s, hs.le⟩
  have hfull := DifferentiableOn.hasFPowerSeriesOnBall (R := s')
    (hf.differentiableOn.mono (Metric.closedBall_subset_ball hsR)) (show 0 < s' from hs)
  have hlocal := (hf A (by simp; exact hr.trans_lt hrR)).hasFPowerSeriesAt
  rw [hfull.hasFPowerSeriesAt.eq_formalMultilinearSeries hlocal] at hfull
  obtain ⟨ρ, hrρ, hρs⟩ := exists_between hrs
  have hρ : 0 < ρ := hr.trans_lt hrρ
  let ρ' : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hρrad : (ρ' : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f A / n.factorial)).radius :=
    (show (ρ' : ℝ≥0∞) < s' by exact_mod_cast hρs).trans_le hfull.r_le
  obtain ⟨C, hC, hbound⟩ := FormalMultilinearSeries.norm_le_div_pow_of_pos_of_lt_radius
    (FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f A / n.factorial))
    (show 0 < ρ' from hρ) hρrad
  refine ⟨C, ρ⁻¹, hC.le, inv_nonneg.mpr hρ.le, ?_, ?_⟩
  · simpa [div_eq_mul_inv, mul_comm] using (div_lt_one hρ).mpr hrρ
  · intro n
    have hn := hbound n
    rw [FormalMultilinearSeries.ofScalars_norm] at hn
    change ‖iteratedDeriv n f A / n.factorial‖ ≤ C / ρ ^ n at hn
    simpa only [div_eq_mul_inv, inv_pow] using hn
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R)) :
    HasSumLocallyUniformlyOn
      (fun (n : ℕ) (p : Sum ι ι → ℂ) => (iteratedDeriv n f A / n.factorial) *
        regCarlsonR n (fun i => p (.inr i) - A) (fun i => p (.inl i)))
      (fun p => regCarlsonTaylorSeries A (fun n => iteratedDeriv n f A / n.factorial)
        (fun i => p (.inr i)) (fun i => p (.inl i)))
      {p : Sum ι ι → ℂ | ‖fun i => p (.inr i) - A‖ < R} := by
  have hnorm : Continuous (fun p : Sum ι ι → ℂ => ‖fun i => p (.inr i) - A‖) := by fun_prop
  have hs : SummableLocallyUniformlyOn
      (fun (n : ℕ) (p : Sum ι ι → ℂ) => (iteratedDeriv n f A / n.factorial) *
        regCarlsonR n (fun i => p (.inr i) - A) (fun i => p (.inl i)))
      {p : Sum ι ι → ℂ | ‖fun i => p (.inr i) - A‖ < R} := by
    apply SummableLocallyUniformlyOn_of_locally_bounded (isOpen_lt hnorm continuous_const)
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, summable_zero, by simp⟩
    obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne hnorm.continuousOn
    obtain ⟨C, q, hC, hq, hqr, ha⟩ :=
      exists_taylor_geometric_bound hf (norm_nonneg _) (hKU hp₀)
    have hp : Continuous (fun p : Sum ι ι → ℂ => fun i => p (.inl i)) := by fun_prop
    obtain ⟨M, hM, hbound⟩ := exists_summable_norm_carlsonTaylor_bounded_variables
      (hK.image hp) hC hq (norm_nonneg _) hqr ha
    refine ⟨M, hM, fun n p hpk => hbound n _ (mem_image_of_mem _ hpk) _ (fun i => ?_)⟩
    exact (norm_le_pi_norm (fun j => p (.inr j) - A) i).trans (hmax hpk)
  exact hs.hasSumLocallyUniformlyOn
end DirichletTransform
