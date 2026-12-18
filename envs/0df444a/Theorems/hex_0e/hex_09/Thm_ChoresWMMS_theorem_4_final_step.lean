-- Prove2me | Theorems.hex_0e.hex_09.Thm_ChoresWMMS_theorem_4_final_step
-- name    : ChoresWMMS.theorem_4_final_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:51:17.249374+00:00
-- url     : https://prove2.me/theorems/0e09aa5a-cadb-5733-80b0-dc0563b96743
-- title:
--   Theorem 4, final step: some $\alpha_i>2-\frac4\Delta-\frac1{k-2}>2-\epsilon$
-- statement:
--   This is the concluding estimate in the proof of Theorem 4 (Appendix C.1).
--
--   Let $0<\epsilon<1$, let $k>4/\epsilon^2$ be an integer, and set $\Delta=2^k$ and $c=2-\frac4\Delta$. Let $\beta_1,\dots,\beta_{k-1}$ satisfy $0\le\beta_i<1$, and let $\alpha_2,\dots,\alpha_{k-1}$ be numbers with
--
--   $$
--   \alpha_i\;\ge\;c+\beta_i-\beta_{i-1}\qquad(2\le i\le k-1).
--   $$
--
--   Then:
--
--   1. some $i\in\{2,\dots,k-1\}$ has
--   $$
--   \alpha_i>2-\frac4\Delta-\frac1{k-2};
--   $$
--   2. moreover,
--   $$
--   2-\frac4\Delta-\frac1{k-2}>2-\epsilon .
--   $$
--
--   In the proof of Theorem 4, $\alpha_i$ is the largest WMMS ratio within group $G_i$, and $\beta_i$ is the share of $M^2_{i+1}$ held by $G_i$. Claim 13 gives $\beta_i<1$, and the constraints come from the per-group estimates. The two items together show that some agent's ratio exceeds $2-\epsilon$.
--
--   **Formalization Note.** Sequences are indexed by natural numbers, and only the indices in the stated ranges are constrained.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 33, last paragraph of the proof of Theorem 4 (LP over alpha_i, beta_i; telescoping sum of beta_i - beta_{i-1})

import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ChoresWMMS

theorem theorem_4_final_step (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (β α : ℕ → ℝ) (hβ0 : ∀ i, 1 ≤ i → i ≤ k - 1 → 0 ≤ β i)
    (hβ1 : ∀ i, 1 ≤ i → i ≤ k - 1 → β i < 1)
    (hmid : ∀ i, 2 ≤ i → i ≤ k - 1 → 2 - 4 / (2 : ℝ) ^ k + β i - β (i - 1) ≤ α i) :
    (∃ i, 2 ≤ i ∧ i ≤ k - 1 ∧ 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) < α i) ∧
      2 - ε < 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) := by sorry

end ChoresWMMS
