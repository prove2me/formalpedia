-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.compactContinuousDerivativeLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:20.268399+00:00
-- url     : https://prove2.me/submissions/807412e2-bcf7-4278-92a5-39fbbb3934c5

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue

open Set
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hS : HasCompactSupport g) :
    ∃ M : ℝ≥0, LipschitzWith M g := by
  obtain ⟨M,hM⟩ := hS.deriv.exists_bound_of_continuousOn hg.continuous_deriv_one.continuousOn
  have H (y : ℝ) : ‖deriv g y‖ ≤ max 0 M := by
    by_cases h : y ∈ tsupport (deriv g)
    · exact (hM y h).trans (le_max_right _ _)
    · have h' : deriv g y = 0 := Function.notMem_support.mp (fun h' => h (subset_closure h'))
      rw [h',norm_zero]
      exact le_max_left _ _
  refine ⟨(max 0 M).toNNReal,?_⟩
  rw [lipschitzWith_iff_dist_le_mul,Real.coe_toNNReal _ (le_max_left _ _)]
  intro u v
  simp only [Real.dist_eq, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hg.differentiable (by norm_num) z) (fun z _ => H z)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ v) (mem_univ u)
