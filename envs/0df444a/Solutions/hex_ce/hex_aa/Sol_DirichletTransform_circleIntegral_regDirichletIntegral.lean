-- Prove2me | solution 1 for DirichletTransform.circleIntegral_regDirichletIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:43:32.56279+00:00
-- url     : https://prove2.me/submissions/7a562a89-44a3-4711-a899-949783e31be1

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Theorems.hex_2c.hex_53.Thm_DirichletTransform_carlsonCauchyKernel_zero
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.carlsonCauchyKernel_zero

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    {F : ℂ → (ι → ℝ) → ℂ}
    (hF : ContinuousOn (fun p : ℂ × (ι → ℝ) => F p.1 p.2)
      (sphere c R ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι)) :
    (∮ s in C(c, R), regDirichletIntegral b (F s)) =
      regDirichletIntegral b (fun u => ∮ s in C(c, R), F s u) := by
  let K := Convexity.StdSimplex.coordinateSet ℝ ι
  let μ := MeasureTheory.Measure.stdSimplexMeasure (ι := ι)
  have hK : IsCompact K := Convexity.StdSimplex.isCompact_coordinateSet ℝ ι
  have hd : IntegrableOn (regDirichletDensity b) K μ := by
    simpa only [mul_one] using integrableOn_regDirichletDensity_mul b hb
      (continuousOn_const : ContinuousOn (fun _ : ι → ℝ => (1 : ℂ)) K)
  have hbase : IntegrableOn (fun p : ℝ × (ι → ℝ) => regDirichletDensity b p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ K) (volume.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa only [one_mul] using
      (integrableOn_const isCompact_Icc.measure_ne_top :
        IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc 0 (2 * Real.pi))).mul_prod hd
  have hkernel : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
      deriv (circleMap c R) p.1 * F (circleMap c R p.1) p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ K) := by
    apply ContinuousOn.mul
    · simp only [deriv_circleMap]
      fun_prop
    · exact hF.comp
        (((continuous_circleMap c R).comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨circleMap_mem_sphere c hR p.1, hp.2⟩)
  have hint := hbase.mul_continuousOn hkernel (isCompact_Icc.prod hK)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  have hswap := integral_integral_swap
    (f := fun θ u => regDirichletDensity b u *
      (deriv (circleMap c R) θ * F (circleMap c R θ) u)) hint
  simpa only [circleIntegral_def_Icc, regDirichletIntegral, smul_eq_mul,
    ← integral_const_mul, mul_left_comm, K, μ] using hswap
end DirichletTransform
