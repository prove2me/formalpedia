-- Prove2me | Theorems.hex_16.hex_90.Thm_MixedPB_bos_total_charge_between_alpha_cost_and_cost
-- name    : MixedPB.bos_total_charge_between_alpha_cost_and_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:02.709765+00:00
-- url     : https://prove2.me/theorems/16909eb2-7d49-543e-98e3-894f7efb64b5
-- title:
--   BOS: total voter charge lies between alpha c(p) and c(p)
-- statement:
--   In the Method of Equal Shares with Bounded Overspending (BOS), the voters' budgets decrease in total by at least $\alpha\,c(p)$ and at most $c(p)$ when an $(\alpha,\rho)$-affordable project $p$ is funded.
--
--   Let $I$ be a participatory budgeting instance, $b_i \ge 0$ the current voter budgets, and $p$ a project with supporters $N_p$. Let $0 < \alpha \le 1$ and $\rho \ge 0$ be such that $p$ is $(\alpha, \rho)$-affordable:
--   $$
--   \alpha \, c(p) = \sum_{i \in N_p} \min\big(b_i, \alpha \rho \, c(p)\big).
--   $$
--   When BOS selects $p$, every supporter's budget is updated to $b_i' = \max(0, b_i - \rho\, c(p))$. Then
--   $$
--   \alpha \, c(p) \;\le\; \sum_{i \in N_p} (b_i - b_i') \;\le\; c(p).
--   $$
--
--   Each supporter is charged $\min(b_i, \rho\,c(p))$, the full share $\rho\,c(p)$ unless the budget runs out. This makes precise the paper's remark (Appendix E) that "unlike for MES, the remaining budget does not have to match the sum of voter budgets". The project's full cost $c(p)$ leaves the remaining budget, but the voters collectively pay somewhere between the fraction $\alpha$ of it and all of it. Any shortfall is "discarded".
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Method of Equal Shares with Bounded Overspending' ((alpha, rho)-affordability and the update b_i = max(0, b_i - rho c(p)))

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem bos_total_charge_between_alpha_cost_and_cost {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : P) (α ρ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (haff : α * I.cost p = ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)) :
    α * I.cost p ≤ ∑ i ∈ supporters I p, (b i - max 0 (b i - ρ * I.cost p)) ∧
      ∑ i ∈ supporters I p, (b i - max 0 (b i - ρ * I.cost p)) ≤ I.cost p := by sorry

end MixedPB
