-- Prove2me | Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt
-- name    : BOLDSelect.Balance.optimal_total_balance_of_hasFDerivAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:38:32.683204+00:00
-- url     : https://prove2.me/theorems/32a0a07c-a64d-5c8d-b43e-4c3d9a4a96cf
-- title:
--   Optimal allocations satisfy the total balance (5) (abstract differentiable form)
-- statement:
--   An optimal allocation of problem (2) satisfies the total balance condition (5). This is proved for an abstract family of differentiable pairwise rates.
--
--   Fix $M$ alternatives with a designated best alternative $x^*$. For every allocation $\gamma$ and $x\ne x^*$, let $G_x(\gamma)$ be a real number, the pairwise rate of $x^*$ against $x$. Let $\alpha$ be a positive allocation with $\sum_x\alpha_x=1$, and suppose that each $G_x$ is (Fréchet) differentiable at $\alpha$ with derivative
--
--   $$
--   dG_x(\alpha)[\delta]=P_x\,\delta_{x^*}+Q_x\,\delta_x,\qquad Q_x>0 .
--   $$
--
--   That is, $G_x$ depends to first order only on the allocations of $x^*$ and $x$. Suppose $\alpha$ is optimal among positive allocations: for every positive $\beta$ with $\sum_x\beta_x=1$ there is $y\ne x^*$ with $G_y(\beta)\le G_x(\alpha)$ for all $x\ne x^*$. Then
--
--   $$
--   \sum_{x\ne x^*}\frac{P_x}{Q_x}=1 .
--   $$
--
--   For the rates (4), the envelope theorem gives $P_x=I_{x^*}(u_x;\mu_{x^*})$ and $Q_x=I_x(u_x;\mu_x)$, where $u_x$ is the minimiser in (4). The conclusion is then exactly the Glynn–Juneja total balance condition (5), $\sum_{x\ne x^*}I_{x^*}(u_x;\mu_{x^*})/I_x(u_x;\mu_x)=1$. The source uses (5) to characterise the optimal allocation and as the target that BOLD learns (Theorem 3).
--
--   **Formalization Note** The derivative is the continuous linear map `P x • proj xstar + Q x • proj x` on `Fin M → ℝ`. Optimality is stated as in `optimal_individual_balance_of_strictMono`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371; Theorem 3, p. 3374.

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem optimal_total_balance_of_hasFDerivAt {M : ℕ} (G : (Fin M → ℝ) → Fin M → ℝ)
    (xstar : Fin M) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (P Q : Fin M → ℝ) (hQ : ∀ x, x ≠ xstar → 0 < Q x)
    (hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (P x • ContinuousLinearMap.proj xstar + Q x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G β y ≤ G α x) :
    ∑ x ∈ univ.erase xstar, P x / Q x = 1 := by sorry

end BOLDSelect.Balance
