-- Prove2me | Theorems.hex_2d.hex_14.Thm_MixedPB_mes_selection_rates_nondecreasing
-- name    : MixedPB.mes_selection_rates_nondecreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:21:00.778906+00:00
-- url     : https://prove2.me/theorems/2d14d5c2-9f92-57aa-99cc-5986bbea4df5
-- title:
--   MES: selection prices $\rho$ are nondecreasing
-- statement:
--   In the Method of Equal Shares (MES), the prices $\rho$ of successively selected projects never decrease. This holds for any additive satisfaction function $\mu\ge0$ (Section 7.2), and so in particular for cost satisfaction.
--
--   Let $s$ be an MES state with nonnegative remaining voter budgets $r_i$. A project $q\notin s$ is *purchasable* if its supporters' remaining budgets sum to at least $c(q)$. Its MES rates are the values $\rho\ge0$ with
--   $$
--   \sum_{i\in N_q}\min\big(r_i,\ \rho\,\mu(q)\big)=c(q).
--   $$
--   Suppose MES selects $p$ at the least rate $\rho$ among all purchasable projects and their least rates. Let $t$ be the next state, in which each supporter $i$ of $p$ pays $\min(r_i,\rho\mu(p))$. If MES then selects $q$ at rate $\sigma$ in state $t$, then
--   $$
--   \rho\le\sigma.
--   $$
--
--   Consequently, along every MES run the selection prices are nondecreasing. This is the classical monotonicity property of MES behind the "price" interpretation of $\rho$, which the proportionality arguments of the paper use implicitly.
--
--   **Formalization Note** The two consecutive steps are expressed by `MESSelects` at `s` and at `mesNext I μ s p ρ`. Nonnegativity of satisfactions and of the remaining budgets is assumed explicitly; both hold for MES runs started from nonnegative budgets.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares) and Section 7.2 (general satisfaction functions; MES with rho(p) from sum_i min(b_i, rho mu(p)) = c(p), after Peters, Pierczynski, Skowron 2021).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_selection_rates_nondecreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p q : P) (ρ σ : ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (hb : MESBudgetNonnegative s)
    (hsel : MESSelects I μ s p ρ)
    (hsel' : MESSelects I μ (mesNext I μ s p ρ) q σ) :
    ρ ≤ σ := by sorry

end MixedPB
