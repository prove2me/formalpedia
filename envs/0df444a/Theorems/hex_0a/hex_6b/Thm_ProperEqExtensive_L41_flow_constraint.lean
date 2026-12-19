-- Prove2me | Theorems.hex_0a.hex_6b.Thm_ProperEqExtensive_L41_flow_constraint
-- name    : ProperEqExtensive.L41.flow_constraint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:04:23.914636+00:00
-- url     : https://prove2.me/theorems/0a6b55a9-e0cc-57a1-b685-ef4e8c830506
-- title:
--   Lemma 4.1 construction satisfies the flow constraint $\sum_{a\in A_j}x^*[ja]=x^*[p_j]$
-- statement:
--   Let $A_j$ be the finite set of actions at a decision point $j$, let $a^*(j)\in A_j$ be a designated best-responding action, and let $k$ assign a natural number to each action. Fix reals $P=x^*[p_j]$ and $\hat\varepsilon$. Define
--
--   $$x^*[ja]=\begin{cases}x^*[p_j]-\sum_{a'\in A_j\setminus\{a^*(j)\}}\hat\varepsilon^{\,k(ja')} & a=a^*(j),\\[2pt] \hat\varepsilon^{\,k(ja)} & \text{otherwise.}\end{cases}$$
--
--   Then the sequence-form flow constraint holds at $j$:
--
--   $$\sum_{a\in A_j}x^*[ja]=x^*[p_j].$$
--
--   This is the recursive definition in the proof of Lemma 4.1. Applying it top-down from $x^*[\emptyset]=1$ makes every flow constraint of the sequence-form polytope hold by construction. Together with nonnegativity (the geometric-tail bound) it shows that "$x^*$ is indeed a valid strategy".
--
--   **Formalization Note** $k(ja)$ is the position of sequence $ja$ in the descending order of $u^*$, and the sum over $A_j\setminus\{a^*(j)\}$ is `A.erase astar`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.1, recursive definition of x*[ja], p. 10 (PDF p. 12).

import Mathlib

namespace ProperEqExtensive.L41

theorem flow_constraint {α : Type} [DecidableEq α] (A : Finset α) (astar : α) (ha : astar ∈ A)
    (P εh : ℝ) (k : α → ℕ) :
    ∑ a ∈ A, (if a = astar then P - ∑ a' ∈ A.erase astar, εh ^ k a' else εh ^ k a) = P := by sorry

end ProperEqExtensive.L41
