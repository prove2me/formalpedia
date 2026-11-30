-- Prove2me | solution 1 for analyticOnNhd_circleIntegral_kernel_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:47.870869+00:00
-- url     : https://prove2.me/submissions/447642c9-b038-48ad-92f7-12502b8f191e

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Theorems.hex_e0.hex_40.Thm_analyticOnNhd_integral_mul_compact_kernel
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace α] [TopologicalSpace α]
  [BorelSpace α] [T2Space α]
omit [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α]
theorem _root_.solution
    {U : Set E} (hU : IsOpen U) {W : Set (E × ℂ)}
    {H : E × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H W)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere c R))
    (hW : ∀ x ∈ U, ∀ s ∈ sphere c R, (x, s) ∈ W) :
    AnalyticOnNhd ℂ (fun x => ∮ s in C(c, R), H (x, s) * f s) U := by
  have hg : ContinuousOn (fun t : ℝ => deriv (circleMap c R) t * f (circleMap c R t))
      (Icc 0 (2 * Real.pi)) := by
    apply ContinuousOn.mul
    · change ContinuousOn (fun t : ℝ => deriv (circleMap c R) t) _
      simp only [deriv_circleMap]
      fun_prop
    · exact hf.comp (continuous_circleMap c R).continuousOn
        (fun t _ => circleMap_mem_sphere c hR t)
  have h := analyticOnNhd_integral_mul_compact_kernel (μ := volume) isCompact_Icc
    (hg.integrableOn_compact isCompact_Icc) (continuous_circleMap c R).continuousOn hU hH
    (fun x hx t _ => hW x hx _ (circleMap_mem_sphere c hR t))
  simpa only [circleIntegral_def_Icc, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
