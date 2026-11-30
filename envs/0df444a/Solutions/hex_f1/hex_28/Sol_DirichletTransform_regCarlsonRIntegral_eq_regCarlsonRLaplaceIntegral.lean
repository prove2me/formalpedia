-- Prove2me | solution 1 for DirichletTransform.regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:00:23.0507+00:00
-- url     : https://prove2.me/submissions/ebd8a9c8-2329-4017-997e-e440835005e2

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
public import Theorems.hex_f2.hex_13.Thm_DirichletTransform_integral_carlsonLaplaceKernel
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
public import Theorems.hex_39.hex_b1.Thm_DirichletTransform_carlsonAffineForm_affine
public import Theorems.hex_1b.hex_1e.Thm_DirichletTransform_carlsonAffineForm_mem_rightHalfPlane
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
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
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_89.hex_b8.Thm_ProbabilityTheory_measurable_regDirichletDensity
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
theorem _root_.solution
    {a : ℂ} (ha : 0 < a.re) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRIntegral (-a) b z = regCarlsonRLaplaceIntegral a b z := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      simp [regCarlsonRIntegral, regCarlsonDirichletAverage, regDirichletIntegral,
        regCarlsonRLaplaceIntegral, regCarlsonSIntegral,
        MeasureTheory.Measure.stdSimplexMeasure_empty]
  | inr hι =>
    let _ := hι
    let μu := MeasureTheory.Measure.stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)
    let μy := volume.restrict (Set.Ioi (0 : ℝ))
    let s : Finset ℝ := Finset.univ.image (fun i => (z i).re)
    have hs : s.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let r : ℝ := s.min' hs
    have hr : 0 < r := by
      have hrmem : r ∈ s := Finset.min'_mem s hs
      rcases Finset.mem_image.mp hrmem with ⟨i, -, hi⟩
      rw [← hi]
      exact hz i
    have hr_le (i : ι) : r ≤ (z i).re := by
      exact Finset.min'_le s _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hWlower {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
        r ≤ (carlsonAffineForm z u).re := by
      have hre : (carlsonAffineForm z u).re = ∑ i, u i * (z i).re := by
        simp [carlsonAffineForm, mul_re]
      rw [hre]
      calc
        r = ∑ i, u i * r := by rw [← Finset.sum_mul, hu.2, one_mul]
        _ ≤ ∑ i, u i * (z i).re := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hr_le i) (hu.1 i)
    let F : ℝ × (ι → ℝ) → ℂ := fun p =>
      (p.1 : ℂ) ^ (a - 1) *
        (regDirichletDensity b p.2 * exp (-(p.1 : ℂ) * carlsonAffineForm z p.2))
    let G : ℝ × (ι → ℝ) → ℂ := fun p =>
      ((p.1 : ℂ) ^ (a - 1) * exp (-(r * p.1))) * regDirichletDensity b p.2
    have hG : Integrable G (μy.prod μu) := by
      have hy := integrableOn_carlsonLaplaceKernel_ofReal (a := a) (r := r) ha hr
      have hu : Integrable (regDirichletDensity b) μu := by
        change IntegrableOn (regDirichletDensity b) (Convexity.StdSimplex.coordinateSet ℝ ι)
          MeasureTheory.Measure.stdSimplexMeasure
        simpa only [mul_one] using integrableOn_regDirichletDensity_mul b hb
          (continuousOn_const : ContinuousOn (fun _ : ι → ℝ => (1 : ℂ)) (Convexity.StdSimplex.coordinateSet ℝ ι))
      simpa [G, μy] using hy.mul_prod hu
    have hFmeas : AEStronglyMeasurable F (μy.prod μu) := by
      have hk : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
          (p.1 : ℂ) ^ (a - 1) * exp (-(p.1 : ℂ) * carlsonAffineForm z p.2))
          (Set.Ioi (0 : ℝ) ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι) := by
        intro p hp
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.mul
        · have hy : ContinuousAt (fun q : ℝ × (ι → ℝ) => (q.1 : ℂ)) p := by
            simpa only [Function.comp_def] using
              (continuous_ofReal.comp continuous_fst).continuousAt
          exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hp.1)).comp_of_eq hy rfl
        · have hy : ContinuousAt (fun q : ℝ × (ι → ℝ) => (q.1 : ℂ)) p := by
            simpa only [Function.comp_def] using
              (continuous_ofReal.comp continuous_fst).continuousAt
          have hW : ContinuousAt (fun q : ℝ × (ι → ℝ) =>
              carlsonAffineForm z q.2) p := by
            simpa only [Function.comp_def] using
              ((continuous_carlsonAffineForm z).comp continuous_snd).continuousAt
          exact continuous_exp.continuousAt.comp (hy.neg.mul hW)
      unfold F μy μu
      rw [Measure.prod_restrict]
      have hk' : AEStronglyMeasurable
          (fun p : ℝ × (ι → ℝ) => (p.1 : ℂ) ^ (a - 1) *
            exp (-(p.1 : ℂ) * carlsonAffineForm z p.2))
          ((volume.prod MeasureTheory.Measure.stdSimplexMeasure).restrict
            (Set.Ioi (0 : ℝ) ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι)) :=
        hk.aestronglyMeasurable
          (measurableSet_Ioi.prod (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet)
      have hd : AEStronglyMeasurable (fun p : ℝ × (ι → ℝ) =>
          regDirichletDensity b p.2)
          ((volume.prod MeasureTheory.Measure.stdSimplexMeasure).restrict
            (Set.Ioi (0 : ℝ) ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι)) :=
        ((measurable_regDirichletDensity b).comp measurable_snd).aestronglyMeasurable
      have hm := hk'.mul hd
      convert hm using 1
      ext p
      change (p.1 : ℂ) ^ (a - 1) *
          (regDirichletDensity b p.2 * exp (-(p.1 : ℂ) * carlsonAffineForm z p.2)) =
        ((p.1 : ℂ) ^ (a - 1) * exp (-(p.1 : ℂ) * carlsonAffineForm z p.2)) *
          regDirichletDensity b p.2
      ring
    have hFle : ∀ᵐ p ∂μy.prod μu, ‖F p‖ ≤ ‖G p‖ := by
      have hp_mem : ∀ᵐ p ∂μy.prod μu,
          p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by
        unfold μy μu
        rw [Measure.prod_restrict]
        exact ae_restrict_mem
          (measurableSet_Ioi.prod (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet)
      filter_upwards [hp_mem] with p hp
      rw [show ‖F p‖ = ‖regDirichletDensity b p.2‖ *
          (Real.exp (-(carlsonAffineForm z p.2).re * p.1) *
            p.1 ^ (a.re - 1)) by
        rw [show F p = regDirichletDensity b p.2 *
            ((p.1 : ℂ) ^ (a - 1) *
              exp (-(p.1 : ℂ) * carlsonAffineForm z p.2)) by unfold F; ring,
          norm_mul, norm_carlsonLaplaceKernel hp.1]]
      rw [show ‖G p‖ = ‖regDirichletDensity b p.2‖ *
          (Real.exp (-r * p.1) * p.1 ^ (a.re - 1)) by
        rw [show G p = regDirichletDensity b p.2 *
            ((p.1 : ℂ) ^ (a - 1) * exp (-(p.1 : ℂ) * (r : ℂ))) by
              have he : (-(r * p.1) : ℂ) = -(p.1 : ℂ) * (r : ℂ) := by
                simp [mul_comm]
              unfold G
              rw [he]
              ring,
          norm_mul, norm_carlsonLaplaceKernel hp.1]
        simp [mul_comm]]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg _ _)
      have hyp : 0 < p.1 := hp.1
      exact Real.exp_le_exp.mpr (by nlinarith [hWlower hp.2])
      all_goals exact hp.1.le
    have hF : Integrable F (μy.prod μu) := Integrable.mono' hG.norm hFmeas hFle
    have houter_eq_F :
        (∫ y : ℝ in Set.Ioi 0,
          (y : ℂ) ^ (a - 1) * regCarlsonSIntegral b (fun i ↦ -(y : ℂ) * z i)) =
          ∫ y, ∫ u, F (y, u) ∂μu ∂μy := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hS : regCarlsonSIntegral b (fun i ↦ -(y : ℂ) * z i) =
          ∫ u, regDirichletDensity b u *
            exp (-(y : ℂ) * carlsonAffineForm z u) ∂μu := by
        unfold regCarlsonSIntegral regCarlsonDirichletAverage regDirichletIntegral μu
        apply setIntegral_congr_fun (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
        intro u hu
        have haff : carlsonAffineForm (fun i ↦ -(y : ℂ) * z i) u =
            -(y : ℂ) * carlsonAffineForm z u := by
          simpa using carlsonAffineForm_affine hu (-(y : ℂ)) 0 z
        change regDirichletDensity b u *
          exp (carlsonAffineForm (fun i ↦ -(y : ℂ) * z i) u) =
            regDirichletDensity b u * exp (-(y : ℂ) * carlsonAffineForm z u)
        rw [haff]
      change (y : ℂ) ^ (a - 1) * regCarlsonSIntegral b (fun i ↦ -(y : ℂ) * z i) =
        ∫ u, F (y, u) ∂μu
      rw [hS]
      rw [← integral_const_mul]
    have hswap :
        (∫ y, ∫ u, F (y, u) ∂μu ∂μy) =
          ∫ u, ∫ y, F (y, u) ∂μy ∂μu :=
      integral_integral_swap hF
    have hinner : ∀ᵐ u ∂μu,
        (∫ y, F (y, u) ∂μy) =
          regDirichletDensity b u *
            (carlsonAffineForm z u ^ (-a) * Gamma a) := by
      have hu_mem : ∀ᵐ u ∂μu, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by
        unfold μu
        exact ae_restrict_mem (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
      filter_upwards [hu_mem] with u hu
      calc
        (∫ y, F (y, u) ∂μy) = regDirichletDensity b u *
            ∫ y : ℝ in Set.Ioi 0,
              (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * carlsonAffineForm z u) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          unfold F
          ring
        _ = regDirichletDensity b u *
            (carlsonAffineForm z u ^ (-a) * Gamma a) := by
          rw [integral_carlsonLaplaceKernel ha
            (carlsonAffineForm_mem_rightHalfPlane hz hu)]
    have hF_eq_R :
        (∫ u, ∫ y, F (y, u) ∂μy ∂μu) =
          Gamma a * regCarlsonRIntegral (-a) b z := by
      rw [integral_congr_ae hinner]
      unfold regCarlsonRIntegral regCarlsonDirichletAverage regDirichletIntegral μu
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
      intro u hu
      ring
    have hout :
        (∫ y : ℝ in Set.Ioi 0,
          (y : ℂ) ^ (a - 1) * regCarlsonSIntegral b (fun i ↦ -(y : ℂ) * z i)) =
          Gamma a * regCarlsonRIntegral (-a) b z :=
      houter_eq_F.trans (hswap.trans hF_eq_R)
    rw [regCarlsonRLaplaceIntegral, hout]
    field_simp [Gamma_ne_zero_of_re_pos ha]
end DirichletTransform
