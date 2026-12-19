-- Prove2me | Theorems.hex_3d.hex_16.Thm_MixedPB_bos_unit_cost_equal_budgets_step_is_mes_step
-- name    : MixedPB.bos_unit_cost_equal_budgets_step_is_mes_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:58:41.2021+00:00
-- url     : https://prove2.me/theorems/3d165cca-6ab1-58ae-8f2c-1cc8b1546d87
-- title:
--   BOS with unit costs and equal budgets makes an MES step
-- statement:
--   In a multiwinner setting (all project costs equal to $1$) where all voters currently hold the same budget $\beta>0$, a BOS step is an MES step. Whenever some project that fits into the remaining budget can be paid in full by its supporters, BOS selects a project that its supporters can pay in full, with $\alpha=1$ and the MES price.
--
--   Let $S$ be the current selected set and let every voter have budget $\beta>0$. Suppose:
--   1. some project $q$ that fits into the remaining budget ($q\notin S$, $c(S)+1\le B$) satisfies $|N_q|\,\beta\ge1$;
--   2. BOS selects a fitting project $p$ with parameters $(\alpha,\rho)$, minimal ratio $\rho/\alpha$ among all fitting projects and all their affordability parameters (Appendix E).
--
--   Then
--   $$
--   |N_p|\,\beta\ \ge\ 1,\qquad \alpha=1,\qquad \rho=\frac1{|N_p|}.
--   $$
--   That is, $p$ is affordable in the MES sense, every supporter pays exactly $1/|N_p|$, and this is the price MES would charge.
--
--   In particular, starting from the equal budgets $\beta=B/n$ of standard (non-mixed) multiwinner elections, the first step of BOS coincides with a step of MES whenever MES can buy anything. BOS's bounded overspending ($\alpha<1$) only becomes active once no fitting project is fully fundable, or once budgets have become unequal.
--
--   **Formalization Note** The step is described by the hypotheses of the `step` constructor of `BOSRun`, with constant budgets `fun _ => β` and unit costs `I.cost r = 1`. The proof uses the ratio lower bound `MixedPB.bos_ratio_lower_bound_by_supporter_money`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending, after Papasotiropoulos et al. 2025) and Section 7.1 (Multiwinner Voting: unit costs).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_unit_cost_equal_budgets_step_is_mes_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β)
    (hunit : ∀ r, I.cost r = 1) (p q : P) (α ρ : ℝ)
    (hq : AffordableAt I B S q) (hqfund : 1 ≤ ((supporters I q).card : ℝ) * β)
    (hp : AffordableAt I B S p)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    1 ≤ ((supporters I p).card : ℝ) * β ∧ α = 1 ∧ ρ = 1 / (supporters I p).card := by sorry

end MixedPB
