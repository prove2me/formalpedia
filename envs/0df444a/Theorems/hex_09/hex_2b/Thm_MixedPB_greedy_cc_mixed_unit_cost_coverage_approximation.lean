-- Prove2me | Theorems.hex_09.hex_2b.Thm_MixedPB_greedy_cc_mixed_unit_cost_coverage_approximation
-- name    : MixedPB.greedy_cc_mixed_unit_cost_coverage_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:35:36.396655+00:00
-- url     : https://prove2.me/theorems/092b8992-1640-5591-a255-886718f600cb
-- title:
--   Mixed GreedyCC: $(1-1/e)$-approximate representation gain (unit costs)
-- statement:
--   In the mixed framework with unit costs, GreedyCC applied after any pre-selection gains at least a $1-(1-1/k)^k\ge1-1/e$ fraction of the best possible increase in represented voters.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$, approval sets $A_i$, and all project costs equal to $1$. Let $P_0$ be any pre-selected set, for example the outcome of Greedy with some greedy share, and let $k\ge1$ be an integer. GreedyCC is run from $P_0$ with budget $c(P_0)+k$, so it may add $k$ projects. For a set $S$ of projects, write
--
--   $$
--   \mathrm{rep}(S)=\{i\in N:A_i\cap S\neq\emptyset\}.
--   $$
--
--   Let $Q$ be any GreedyCC outcome. Then for every set $O$ of at most $k$ projects,
--
--   $$
--   |\mathrm{rep}(Q)|-|\mathrm{rep}(P_0)|\;\ge\;\Big(1-\big(1-\tfrac1k\big)^k\Big)\Big(|\mathrm{rep}(P_0\cup O)|-|\mathrm{rep}(P_0)|\Big),
--   $$
--
--   and the same holds with the factor $1-e^{-1}$.
--
--   This gives the GreedyCC component of a mixed rule (Appendix E) a worst-case guarantee on the represented-voter measure of Definition 16, relative to every way of spending its share of the budget. The special case $P_0=\emptyset$ is the classical Nemhauser–Wolsey–Fisher bound.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC adapted to pre-selected projects) and Definition 16; greedy coverage bound of Nemhauser, Wolsey, Fisher (1978), Math. Programming 14

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_mixed_unit_cost_coverage_approximation {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (k : ℕ) (hk : 0 < k) (hc : ∀ p, I.cost p = 1)
    (P₀ Q : Finset P) (hQ : IsGreedyCCOutcome I (costSet I P₀ + k) P₀ Q)
    (O : Finset P) (hO : O.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) *
        (((representedVoters I (P₀ ∪ O)).card : ℝ) - (representedVoters I P₀).card)
      ≤ ((representedVoters I Q).card : ℝ) - (representedVoters I P₀).card ∧
    (1 - Real.exp (-1)) *
        (((representedVoters I (P₀ ∪ O)).card : ℝ) - (representedVoters I P₀).card)
      ≤ ((representedVoters I Q).card : ℝ) - (representedVoters I P₀).card := by sorry

end MixedPB
