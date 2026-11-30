-- Prove2me | solution 1 for ProbabilityTheory.regDirichletIntegral_analyticOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:03:04.075665+00:00
-- url     : https://prove2.me/submissions/38ea3f82-6eaf-4a46-abc4-ba32a3a3b0b0

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Theorems.hex_6f.hex_af.Thm_ProbabilityTheory_analyticOnNhd_prod_invGamma
public import Theorems.hex_d0.hex_dd.Thm_ProbabilityTheory_hasFDerivAt_mvBetaMonomial
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_5d.hex_c0.Thm_Complex_integrableOn_mvBetaMonomial_mul_log
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_b7.hex_81.Thm_ProbabilityTheory_regDirichletIntegral_eq_prod_invGamma_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_5f.hex_7c.Thm_analyticOnNhd_integral_of_dominated_of_fderiv_le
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
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    AnalyticOn ℂ (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      have hconst : (fun b : ι → ℂ ↦ regDirichletIntegral b f) = fun _ ↦ 0 := by
        funext b
        simp [regDirichletIntegral, stdSimplexMeasure_empty]
      rw [hconst]
      exact analyticOn_const
  | inr hι =>
    let _ := hι
    have hH : AnalyticOnNhd ℂ (fun b : ι → ℂ ↦ ∏ i, (Gamma (b i))⁻¹) Set.univ :=
      analyticOnNhd_prod_invGamma
    let μ := stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)
    let G : (ι → ℂ) → ℂ := fun b ↦
      ∫ u, (∏ i, (u i : ℂ) ^ (b i - 1)) * f u ∂μ
    have hG : AnalyticOnNhd ℂ G mvBetaConvergent := by
      refine analyticOnNhd_integral_of_dominated_of_fderiv_le
        (μ := μ) (U := mvBetaConvergent) (F := fun b u ↦
          (∏ i, (u i : ℂ) ^ (b i - 1)) * f u)
        Complex.isOpen_mvBetaConvergent ?_
      intro b hb
      let α : ι → ℝ := fun i ↦ (b i).re / 2
      have hα i : 0 < α i := half_pos (hb i)
      let s : Set (ι → ℂ) := {c | ∀ i, α i < (c i).re}
      have hsopen : IsOpen s := by
        rw [show s = ⋂ i, {c : ι → ℂ | α i < (c i).re} by ext c; simp [s]]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_lt continuous_const
            (Complex.continuous_re.comp (continuous_apply i))
      have hsb : b ∈ s := fun i ↦ half_lt_self (hb i)
      have hs_nhds : s ∈ 𝓝 b := hsopen.mem_nhds hsb
      let a : ι → ℂ := fun i ↦ (α i : ℂ)
      have ha : a ∈ mvBetaConvergent := fun i ↦ by simpa [a] using hα i
      obtain ⟨Cf, hCf⟩ := bddAbove_def.mp
        ((Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).bddAbove_image hf.norm)
      let C : ℝ := max Cf 0
      have hC0 : 0 ≤ C := le_max_right _ _
      have hf_le : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, ‖f u‖ ≤ C := fun u hu ↦
        (hCf _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
      let bound : (ι → ℝ) → ℝ := fun u ↦
        C * ∑ i, ‖(∏ j, (u j : ℂ) ^ (a j - 1)) * Complex.log (u i : ℂ)‖
      let p : ι → ((ι → ℂ) →L[ℂ] ℂ) :=
        fun i ↦ (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
      let F' : (ι → ℂ) → (ι → ℝ) → (ι → ℂ) →L[ℂ] ℂ := fun c u ↦
        ∑ i, ((Complex.log (u i : ℂ) * (∏ j, (u j : ℂ) ^ (c j - 1)) * f u) • p i)
      refine ⟨s, bound, F', hs_nhds, ?meas, ?int, ?F'meas, ?bd, ?bdint, ?diff⟩
      · filter_upwards [hs_nhds] with c hc
        have hc' : c ∈ mvBetaConvergent := fun i ↦ (hα i).trans (hc i)
        exact ((integrableOn_mvBetaMonomial c hc').mul_continuousOn hf
          (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)).1
      · change IntegrableOn (fun u ↦ (∏ i, (u i : ℂ) ^ (b i - 1)) * f u)
            (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure
        exact (integrableOn_mvBetaMonomial b hb).mul_continuousOn hf
          (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)
      · apply Finset.aestronglyMeasurable_fun_sum
        intro i _
        have hmono := (integrableOn_mvBetaMonomial_mul_log b hb i).aestronglyMeasurable
        have hfmeas :=
          hf.aestronglyMeasurable (μ := stdSimplexMeasure)
            (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
        have hscal : AEStronglyMeasurable
            (fun u ↦ Complex.log (u i : ℂ) * (∏ j, (u j : ℂ) ^ (b j - 1)) * f u) μ :=
          (hmono.mul hfmeas).congr <| Eventually.of_forall fun u ↦ by
            simp [mul_assoc, mul_left_comm, mul_comm]
        exact hscal.smul_const _
      · filter_upwards [self_mem_ae_restrict (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet,
            ae_zero_lt_of_mem_stdSimplex (ι := ι)] with u hu hupos
        intro c hc
        have hui i : 0 < u i := hupos i
        have hui1 i : u i ≤ 1 :=
          (hu.2.symm ▸ Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i))
        have hmon : ‖∏ j, (u j : ℂ) ^ (c j - 1)‖ ≤
            ‖∏ j, (u j : ℂ) ^ (a j - 1)‖ := by
          simp only [norm_prod]
          refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          have hjpos : 0 < u j := hui j
          rw [norm_cpow_eq_rpow_re_of_pos hjpos, norm_cpow_eq_rpow_re_of_pos hjpos]
          simp only [sub_re, one_re]
          exact Real.rpow_le_rpow_of_exponent_ge hjpos (hui1 j)
            (sub_le_sub_right (le_of_lt (hc j)) 1)
        have hproj (i : ι) : ‖p i‖ ≤ 1 :=
          (p i).opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1) fun v ↦ by
            simpa [p] using (norm_le_pi_norm v i)
        have hsum : ‖F' c u‖ ≤
            ∑ i, ‖Complex.log (u i : ℂ)‖ *
              ‖∏ j, (u j : ℂ) ^ (c j - 1)‖ * ‖f u‖ := by
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_left (hproj i) (by positivity) |>.trans_eq ?_
          ring
        refine hsum.trans ?_
        calc
          ∑ i, ‖Complex.log (u i : ℂ)‖ *
              ‖∏ j, (u j : ℂ) ^ (c j - 1)‖ * ‖f u‖ ≤
            ∑ i, ‖Complex.log (u i : ℂ)‖ *
              ‖∏ j, (u j : ℂ) ^ (a j - 1)‖ * C := by
            gcongr <;> first | exact hmon | exact hf_le u hu
          _ = C * ∑ i, ‖(∏ j, (u j : ℂ) ^ (a j - 1)) * Complex.log (u i : ℂ)‖ := by
            simp [norm_mul, mul_comm, mul_left_comm, Finset.mul_sum]
          _ = bound u := rfl
      · have hterm i := (integrableOn_mvBetaMonomial_mul_log a ha i).norm
        have hsum := integrable_finsetSum (s := Finset.univ) fun i _ ↦ hterm i
        simpa [bound] using hsum.const_mul C
      · filter_upwards [self_mem_ae_restrict (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet,
            ae_zero_lt_of_mem_stdSimplex (ι := ι)] with u hu hupos
        intro c hc
        have hmon := hasFDerivAt_mvBetaMonomial hupos c
        have hfconst : HasFDerivAt (fun _ : ι → ℂ ↦ f u)
            (0 : (ι → ℂ) →L[ℂ] ℂ) c := hasFDerivAt_const (f u) c
        have hmul := hmon.mul hfconst
        have hF'eq :
            f u • ∑ i, (Complex.log (u i : ℂ) *
                ∏ j, (u j : ℂ) ^ (c j - 1)) • p i =
              F' c u := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
          simp [F', p, mul_assoc, mul_left_comm, mul_comm]
        refine hmul.congr_fderiv ?_
        have hz : ((∏ i, (u i : ℂ) ^ (c i - 1)) • (0 : (ι → ℂ) →L[ℂ] ℂ)) = 0 := by
          ext v; simp
        rw [hz, zero_add]
        simpa [p] using hF'eq
    have hEq : (fun b ↦ regDirichletIntegral b f) =
        fun b ↦ (∏ i, (Gamma (b i))⁻¹) * G b := by
      funext b
      exact regDirichletIntegral_eq_prod_invGamma_mul b f
    rw [hEq]
    exact ((hH.mono (Set.subset_univ _)).mul hG).analyticOn
end ProbabilityTheory
