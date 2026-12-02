-- Prove2me | Theorems.hex_16.hex_a7.Thm_EmulationFeedback_finite_horizon_bound
-- name    : EmulationFeedback.finite_horizon_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:12.904769+00:00
-- url     : https://prove2.me/theorems/16a735b8-2041-5e66-b3ea-18f621b297fb
-- title:
--   Finite-horizon accumulation of state and feedback-input discrepancies
-- statement:
--   Assume nonnegative constants and nonnegative discrepancy signals with $u_t\le c x_t+\eta$ and $x_{t+1}\le a x_t+b u_t+\delta$. For each natural horizon $t$, the state discrepancy is at most $(a+bc)^t x_0+(\delta+b\eta)\sum_{k=0}^{t-1}(a+bc)^k$. The empty sum is zero, and the expression also applies at unit gain.
-- source:
--   Original finite-horizon scalar comparison exercise, motivated by A. Girard & G. J. Pappas (2007), §§II–III, https://doi.org/10.1109/TAC.2007.895849 ; S. Wang-Chen et al., https://doi.org/10.1038/s41592-024-02497-y .

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationFeedback
theorem finite_horizon_bound (a b c δ η : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (x u : Nat → ℝ) (hx : ∀ t, 0 ≤ x t) (hu : ∀ t, 0 ≤ u t)
    (hinput : ∀ t, u t ≤ c * x t + η)
    (hstep : ∀ t, x (t+1) ≤ a * x t + b * u t + δ) :
    ∀ t : Nat, x t ≤ (a + b * c)^t * x 0 +
      (δ + b * η) * ∑ k ∈ Finset.range t, (a + b * c)^k := by sorry
end EmulationFeedback
