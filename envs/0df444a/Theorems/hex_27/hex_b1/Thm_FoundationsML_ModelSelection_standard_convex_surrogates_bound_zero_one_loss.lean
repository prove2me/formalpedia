-- Prove2me | Theorems.hex_27.hex_b1.Thm_FoundationsML_ModelSelection_standard_convex_surrogates_bound_zero_one_loss
-- name    : FoundationsML.ModelSelection.standard_convex_surrogates_bound_zero_one_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:29:41.566132+00:00
-- url     : https://prove2.me/theorems/27b1f18c-0c8d-582d-b062-982298c2ec3d
-- title:
--   Hinge, exponential, logistic, square and squared hinge losses are convex upper bounds on the zero-one loss
-- statement:
--   The standard convex surrogates upper bound the zero-one loss (Section 4.7).
--
--   Section 4.7 replaces the zero-one loss $1_{yh(x)\le0}$ by $\Phi(-yh(x))$ for a convex function $\Phi:\mathbb R\to\mathbb R$ that upper bounds it. Theorem 4.7 additionally requires $\Phi$ to be non-decreasing. The book lists the following instances:
--
--   1. the **hinge loss** $\Phi(u)=\max(0,1+u)$;
--   2. the **exponential loss** $\Phi(u)=e^u$;
--   3. the **logistic loss** $\Phi(u)=\log_2(1+e^u)$;
--   4. the **square loss** $\Phi(u)=(1+u)^2$ (Exercise 4.2);
--   5. the **squared hinge loss** $\Phi(u)=\max(0,1+u)^2$ (Exercise 4.3).
--
--   This theorem asserts that each of these five functions $\Phi$ is convex on $\mathbb R$ and satisfies
--   $$1_{u\le0}\ \le\ \Phi(-u)\qquad\text{for all }u\in\mathbb R,$$
--   so that $\Phi(-yh(x))\ge1_{yh(x)\le0}$. Moreover, every one of them except the square loss is non-decreasing.
--
--   These are exactly the hypotheses under which `scoring_risk_le_expected_phi_loss` gives $R(h)\le\mathcal L_\Phi(h)$ and Theorem 4.7 bounds the excess error. The square loss is not monotone; for it, Theorem 4.7 applies in its strengthened form `convex_surrogate_bound_of_zero_le`, which only needs $\Phi(0)\le\Phi(w)$ for $w\ge0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6-4.7 (pp. 73-75: convex surrogate upper bounds of the zero-one loss), list of losses after Theorem 4.7 (p. 77) and Exercises 4.2-4.3 (p. 78)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The standard convex surrogate losses of Section 4.7 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, pp. 73–78): the hinge loss `max(0, 1 + u)`,
the exponential loss `e^u`, the logistic loss `log₂(1 + e^u)`, the square loss `(1 + u)^2` and the
squared hinge loss `max(0, 1 + u)^2` are convex functions `Φ` with `1_{u ≤ 0} ≤ Φ(−u)` for all `u`
(i.e. `Φ(−y h(x))` upper bounds the zero-one loss `1_{y h(x) ≤ 0}`), and all except the square
loss are non-decreasing. -/
theorem standard_convex_surrogates_bound_zero_one_loss :
    (ConvexOn ℝ Set.univ (fun u : ℝ => max 0 (1 + u)) ∧ Monotone (fun u : ℝ => max 0 (1 + u)) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ max 0 (1 + -u)) ∧
    (ConvexOn ℝ Set.univ Real.exp ∧ Monotone Real.exp ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Real.exp (-u)) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) ∧
      Monotone (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Real.logb 2 (1 + Real.exp (-u))) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (1 + u) ^ 2) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ (1 + -u) ^ 2) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (max 0 (1 + u)) ^ 2) ∧
      Monotone (fun u : ℝ => (max 0 (1 + u)) ^ 2) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ (max 0 (1 + -u)) ^ 2) := by sorry

end FoundationsML.ModelSelection
