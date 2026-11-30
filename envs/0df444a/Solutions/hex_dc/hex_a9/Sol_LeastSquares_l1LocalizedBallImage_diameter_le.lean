-- Prove2me | solution 1 for LeastSquares.l1LocalizedBallImage_diameter_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:55.439875+00:00
-- url     : https://prove2.me/submissions/27078c41-734d-43ab-a63a-80add2b0dbf5

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_d2.hex_5f.Thm_LeastSquares_l1EmpiricalImage_dist_zero

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ} (hδ : 0 ≤ δ)
    {θ_star : EuclideanSpace ℝ (Fin d)} {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    Metric.diam (l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x)) ≤ 2 * δ := by
  apply Metric.diam_le_of_forall_dist_le (by linarith)
  intro v₁ ⟨h₁, hh₁, hv₁⟩ v₂ ⟨h₂, hh₂, hv₂⟩
  have hdist1 : dist v₁ 0 ≤ δ := by
    rw [← hv₁, l1EmpiricalImage_dist_zero]
    exact hh₁.2
  have hdist2 : dist v₂ 0 ≤ δ := by
    rw [← hv₂, l1EmpiricalImage_dist_zero]
    exact hh₂.2
  calc dist v₁ v₂ ≤ dist v₁ 0 + dist 0 v₂ := dist_triangle v₁ 0 v₂
    _ = dist v₁ 0 + dist v₂ 0 := by rw [dist_comm 0 v₂]
    _ ≤ δ + δ := add_le_add hdist1 hdist2
    _ = 2 * δ := by ring
end LeastSquares
