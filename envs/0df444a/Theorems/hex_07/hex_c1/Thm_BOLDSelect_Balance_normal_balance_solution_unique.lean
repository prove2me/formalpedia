-- Prove2me | Theorems.hex_07.hex_c1.Thm_BOLDSelect_Balance_normal_balance_solution_unique
-- name    : BOLDSelect.Balance.normal_balance_solution_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:03:01.34228+00:00
-- url     : https://prove2.me/theorems/07c1a21c-9c6f-55c0-b4eb-bedf2820fd7c
-- title:
--   Normal case: the optimality conditions (7)–(8) have a unique solution
-- statement:
--   For normal sampling distributions, the optimality conditions (7)–(8) have at most one solution among positive allocations.
--
--   Let alternative $x\in\{1,\dots,M\}$ have normal samples with mean $\mu_x$ and variance $\lambda_x^2>0$, and let $x^*$ be the unique best alternative ($\mu_x<\mu_{x^*}$ for $x\ne x^*$). Suppose two allocations $\alpha,\beta$ with positive entries and $\sum_x\alpha_x=\sum_x\beta_x=1$ both satisfy the total balance condition (7),
--
--   $$
--   \Big(\frac{\alpha_{x^*}}{\lambda_{x^*}}\Big)^2=\sum_{x\ne x^*}\Big(\frac{\alpha_x}{\lambda_x}\Big)^2 ,
--   $$
--
--   and the individual balance conditions (8),
--
--   $$
--   \frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}=\frac{(\mu_y-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_y^2/\alpha_y}\qquad(x,y\ne x^*),
--   $$
--
--   and likewise for $\beta$. Then $\alpha=\beta$.
--
--   The source speaks of BOLD learning "the solution" to the optimality conditions (5)–(6) (pp. 3373–3375). In the normal case these become (7)–(8), and this theorem shows the solution is unique, so the limit learned by BOLD is well defined.
--
--   **Formalization Note** The variances $\lambda_x^2$ are the positive reals `s x`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, equations (7)-(8), p. 3371; §4, 'BOLD learns the solution to (5)-(6)', p. 3373.

import Mathlib

open Finset

namespace BOLDSelect.Balance

theorem normal_balance_solution_unique {M : ℕ} (μ s α β : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7α : α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x)
    (h8α : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
      (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y))
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (h7β : β xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, β x ^ 2 / s x)
    (h8β : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / β xstar + s x / β x) =
      (μ y - μ xstar) ^ 2 / (s xstar / β xstar + s y / β y)) :
    α = β := by sorry

end BOLDSelect.Balance
