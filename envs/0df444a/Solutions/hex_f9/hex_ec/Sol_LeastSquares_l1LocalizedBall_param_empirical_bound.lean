-- Prove2me | solution 1 for LeastSquares.l1LocalizedBall_param_empirical_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:33.253367+00:00
-- url     : https://prove2.me/submissions/4f2d66b8-92ed-4eff-8b84-bdd135ec8140

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_0c.hex_e2.Thm_LeastSquares_l1LocalizedBall_param_bound
import Theorems.hex_21.hex_ab.Thm_LeastSquares_empiricalNorm_le_l1norm_of_columnNormBound


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hcol : columnNormBound x) (hn : 0 < n)
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => @inner ℝ _ _ Δ y) ∧
      empiricalNorm n (fun i => @inner ℝ _ _ Δ (x i)) ≤ min δ (l1norm Δ) := by
  obtain ⟨Δ, hΔ_bound, hΔ_eq, hΔ_norm⟩ := l1LocalizedBall_param_bound hθ_star hh
  use Δ, hΔ_bound, hΔ_eq
  apply le_min hΔ_norm
  rw [hΔ_eq] at hh
  -- Use column norm bound
  exact empiricalNorm_le_l1norm_of_columnNormBound x Δ hcol hn
end LeastSquares
