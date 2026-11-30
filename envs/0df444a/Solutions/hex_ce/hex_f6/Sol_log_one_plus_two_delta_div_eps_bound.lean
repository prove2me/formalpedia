-- Prove2me | solution 1 for log_one_plus_two_delta_div_eps_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:39.896391+00:00
-- url     : https://prove2.me/submissions/1fac2aeb-dd70-49b8-83ae-cf01c5094547

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {δ ε : ℝ} (hδ : 0 < δ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    Real.log (1 + 2 * δ / ε) ≤ Real.log (1 + 2 * δ) - Real.log ε := by
  have h_ineq : 1 + 2 * δ / ε ≤ (1 + 2 * δ) / ε := by
    rw [add_div]
    have h1 : 1 ≤ 1 / ε := by rw [one_le_div hε_pos]; linarith
    linarith
  have h12δ_pos : 0 < 1 + 2 * δ := by linarith
  calc Real.log (1 + 2 * δ / ε)
      ≤ Real.log ((1 + 2 * δ) / ε) := by
        apply Real.log_le_log (by positivity) h_ineq
      _ = Real.log (1 + 2 * δ) - Real.log ε := by
        rw [Real.log_div (ne_of_gt h12δ_pos) (ne_of_gt hε_pos)]
