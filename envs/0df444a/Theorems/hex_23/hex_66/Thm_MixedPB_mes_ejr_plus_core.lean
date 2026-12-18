-- Prove2me | Theorems.hex_23.hex_66.Thm_MixedPB_mes_ejr_plus_core
-- name    : MixedPB.mes_ejr_plus_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:25:28.957364+00:00
-- url     : https://prove2.me/theorems/23668daf-a0ef-5b23-ba1b-e7e1dcba960f
-- title:
--   EJR+ core of MES (terminal run with budgets at least beta)
-- statement:
--   **The EJR+ core of the Method of Equal Shares.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, approval sets $A_i$, and supporter sets $N_p$. Use cost satisfaction, $u_i(S)=c(S\cap A_i)$. Run MES (with arbitrary tie-breaking) from the pre-selected set $P_0$ and initial MES budgets $(b_i)_{i\in N}$ with
--
--   $$
--   b_i\ \ge\ \beta\quad\text{and}\quad b_i\ge 0\qquad\text{for all } i\in N,
--   $$
--
--   until it terminates, i.e. until no unselected project is affordable by its supporters. Let $P^*\supseteq P_0$ be the outcome. Then there is **no** project $p\notin P^*$ and nonempty group $N'\subseteq N_p$ such that
--
--   $$
--   u_i(P^*)-u_i(P_0)+c(p)\ \le\ |N'|\,\beta\qquad\text{for all } i\in N'.
--   $$
--
--   This is the core of the proofs of Theorems 1, 2, 3 and 5. With the Null method ($b_i=\alpha B/n$, $\beta=\alpha B/n$), it yields $\alpha$-budget EJR+ up to any project. With a pre-allocation whose MES budgets are bounded below as in Theorem 2, it yields the corresponding stronger guarantees. The satisfaction from $P_0$ is subtracted, which only weakens the hypothesis compared with $c(A_i\cap P^*)+c(p)\le|N'|\beta$.
--
--   **Formalization Note** Uses `MESRun`, `MESTerminal`, `voterSatisfaction`, and `supporters` from `Definitions.Def_MixedPB_MES`, with $\mu=c$ (cost satisfaction).
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 1 (contradiction argument), generalized to initial budgets b_i >= beta as used in Theorems 2, 3, 5

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- EJR+ core of MES (proof of Theorem 1, generalized): consider a terminal run of MES with
cost satisfaction from the state `(P₀, b)` in which every voter's initial MES budget is at least
`β`. Then there is no project `p` outside the outcome together with a nonempty group `N' ⊆ N_p`
such that, for every `i ∈ N'`, the satisfaction `i` gained from MES-selected projects plus `c(p)`
is at most `|N'| β`. -/
theorem mes_ejr_plus_core {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (b : Fin n → ℝ) (β : ℝ)
    (hb : ∀ i, β ≤ b i) (hb0 : ∀ i, 0 ≤ b i)
    (u : MESState n P) (hrun : MESRun I I.cost ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (hN' : N' ⊆ supporters I p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i u.chosen - voterSatisfaction I I.cost i P₀ +
      I.cost p ≤ (N'.card : ℝ) * β) : False := by sorry

end MixedPB
