-- Prove2me | Theorems.hex_42.hex_5f.Thm_MixedPB_greedy_with_preselection_half_approximation
-- name    : MixedPB.greedy_with_preselection_half_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:23:35.252733+00:00
-- url     : https://prove2.me/theorems/425fc2a9-bd1b-52eb-ae06-992b1af7ea1e
-- title:
--   Greedy with pre-selection: a 1/2-approximation among outcomes containing P0
-- statement:
--   Let $I$ be a participatory budgeting instance with cost satisfaction, so that $uw(S)=\sum_{p\in S}|N_p|\,c(p)$. Let $P_0$ be a pre-selected set and $B_{\mathrm G}$ a Greedy budget with $c(P_0)\le B_{\mathrm G}$. Assume that every project outside $P_0$ fits on top of $P_0$ by itself, that is, $c(P_0)+c(p)\le B_{\mathrm G}$ for all $p\notin P_0$. Let $Q$ be any outcome of $\mathrm{Greedy}(B_{\mathrm G},P_0)$ (either variant, any tie-breaking).
--
--   Then there is a project $p$ with $c(P_0\cup\{p\})\le B_{\mathrm G}$ such that every outcome $S\supseteq P_0$ with $c(S)\le B_{\mathrm G}$ satisfies
--   $$
--   uw(S)\le uw(Q)+uw(\{p\})\qquad\text{and}\qquad uw(S)\le 2\max\bigl(uw(Q),\,uw(P_0\cup\{p\})\bigr).
--   $$
--
--   This is the mixed-rule form of the "greedy or best single item" $\tfrac12$-approximation. Among all budget-feasible outcomes that keep the pre-selected projects, the better of Greedy's outcome and $P_0$ plus one suitable project achieves at least half of the optimal welfare.
--
--   **Formalization Note** The project type is assumed nonempty. Greedy outcomes are `IsGreedyOutcome I v B_G P₀ Q` for either variant `v`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy(B_G,P0) greedily maximizes welfare given that P0 must be included; efficiency up to one project; knapsack analogy).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem greedy_with_preselection_half_approximation {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Q : Finset P)
    (hP₀ : costSet I P₀ ≤ B_G) (hcost : ∀ p, p ∉ P₀ → costSet I P₀ + I.cost p ≤ B_G)
    (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    ∃ p, FeasibleAt I B_G (insert p P₀) ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
      welfare I S ≤ welfare I Q + welfare I {p} ∧
      welfare I S ≤ 2 * max (welfare I Q) (welfare I (insert p P₀)) := by sorry

end MixedPB
