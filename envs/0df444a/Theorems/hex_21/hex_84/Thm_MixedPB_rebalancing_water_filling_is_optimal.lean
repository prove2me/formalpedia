-- Prove2me | Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal
-- name    : MixedPB.rebalancing_water_filling_is_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:47:29.854235+00:00
-- url     : https://prove2.me/theorems/2184aa96-75d1-5074-b0f1-bcfd3c5c4a04
-- title:
--   Water-filling rebalancing is optimal
-- statement:
--   This is the water-filling description of the rebalancing step of Definition 7 (footnote 6 of the paper).
--
--   Let $I$ be a participatory-budgeting instance with total budget $B$ and voters $N=\{1,\dots,n\}$, let $\alpha\ge 0$, and let $(\pi_i)_{i\in N}$ be the voter payments for the pre-selected projects. Fix a water level $L\in\mathbb R$ and define the voter budgets
--   $$
--   b_i=\max\{0,\;L-\pi_i\}\qquad(i\in N).
--   $$
--   Assume that this pours exactly the available amount of water, $\sum_{i\in N} b_i=\alpha B$, and that the level reaches at least one floor bar, i.e. $\pi_j\le L$ for some voter $j$. Then:
--
--   1. $(b_i)_{i\in N}$ is a rebalanced budget profile in the sense of Definition 7: it is a nonnegative budget profile of total $\alpha B$ that maximizes the minimum total endowment $\min_{i\in N}(\pi_i+b_i)$ among all such profiles;
--   2. the minimum total endowment of $(b_i)$ equals the water level $L$.
--
--   The paper describes rebalancing as "pouring $\alpha B$ square units of water into a 2D bucket" whose floor is the bar chart of the payments $\pi_i$; this statement makes precise that the water-filling profile is indeed an optimal rebalancing.
--
--   **Formalization Note** Rebalancing is the predicate `IsRebalanced` from the platform definition `Def_MixedPB_Preallocation`; the minimum endowment is expressed with `IsMinimumEndowment`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing process) and its footnote describing rebalancing as pouring alpha*B units of water into a 2D bucket; arXiv 2606.23320v2

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalancing_water_filling_is_optimal {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) (L : ℝ)
    (hb : ∀ i, b i = max 0 (L - π i))
    (hsum : ∑ i, b i = α * I.budget)
    (hlow : ∃ i, π i ≤ L) :
    IsRebalanced I α π b ∧ IsMinimumEndowment π b L := by sorry

end MixedPB
