-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.circle_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:49.504689+00:00
-- url     : https://prove2.me/submissions/854a8fa4-f430-475f-9fbe-33535a711102

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution (ν : Measure X) [IsFiniteMeasure ν] (f : ℂ → X → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn (fun p : ℂ × X => f p.1 p.2) (sphere c R ×ˢ Set.univ)) {M : ℝ}
    (hM : ∀ z ∈ sphere c R, ∀ x, ‖f z x‖ ≤ M) :
    (∮ z in C(c, R), ∫ x, f z x ∂ν) = ∫ x, (∮ z in C(c, R), f z x) ∂ν := by
  have h1 : Continuous fun p : ℝ × X => f (circleMap c R p.1) p.2 :=
    hf.comp_continuous (((continuous_circleMap c R).comp continuous_fst).prodMk continuous_snd)
      fun p => ⟨circleMap_mem_sphere c hR p.1, Set.mem_univ _⟩
  have hG : Continuous fun p : ℝ × X => deriv (circleMap c R) p.1 • f (circleMap c R p.1) p.2 := by
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 R).comp continuous_fst).mul continuous_const).smul h1
  have hint : Integrable (Function.uncurry fun θ x => deriv (circleMap c R) θ • f (circleMap c R θ) x)
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod ν) := by
    refine Integrable.of_bound hG.aestronglyMeasurable (R * M) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, deriv_circleMap, smul_eq_mul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
      abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hM _ (circleMap_mem_sphere c hR p.1) p.2) hR
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  calc ∫ θ in Set.Ioc 0 (2 * π), deriv (circleMap c R) θ • ∫ x, f (circleMap c R θ) x ∂ν
      = ∫ θ in Set.Ioc 0 (2 * π), ∫ x, deriv (circleMap c R) θ • f (circleMap c R θ) x ∂ν := by
        congr 1; ext θ; exact (integral_smul _ _).symm
    _ = _ := integral_integral_swap hint
end PositivityTheory.Rg.Rsw.L.LCfRel
