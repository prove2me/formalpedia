-- Prove2me | Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
-- name    : MixedPB.mes_ejr_plus_core_individual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:40:18.32799+00:00
-- url     : https://prove2.me/theorems/276b6599-d717-54f5-a520-08a118bd67d8
-- title:
--   EJR+ core of MES with voter-specific budgets
-- statement:
--   **The EJR+ core of MES with voter-specific budgets.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, approval sets $A_i$, and supporter sets $N_p$, with cost satisfaction $u_i(S)=c(S\cap A_i)$. Run MES (with arbitrary tie-breaking) from the pre-selected set $P_0$ and nonnegative initial MES budgets $(b_i)_{i\in N}$ until termination. Let $P^*\supseteq P_0$ be the outcome. Then there is **no** project $p\notin P^*$ and nonempty group $N'\subseteq N_p$ such that
--
--   $$
--   u_i(P^*)-u_i(P_0)+c(p)\ \le\ |N'|\,b_i\qquad\text{for all } i\in N'.
--   $$
--
--   This generalizes [mes_ejr_plus_core](p2m:theorem/23668daf-a0ef-5b23-ba1b-e7e1dcba960f), where all budgets are at least a common $\beta$, to voter-specific budgets. Voter-specific budgets are what pre-allocation methods produce. For instance, in Case 1 of the proof of Theorem 2, voters have endowments $\pi_i+b_i\ge\alpha_vB/n$ and paid at most $u_i(P_0)/|N'|$ for $P_0$, so the hypothesis follows from $c(A_i\cap P^*)+c(p)\le|N'|\alpha_vB/n$.
--
--   **Formalization Note** Uses `MESRun`, `MESTerminal`, `voterSatisfaction`, and `supporters` from `Definitions.Def_MixedPB_MES`, with $\mu=c$.
-- source:
--   arXiv:2606.23320v2, Section 4, proofs of Theorem 1 and Theorem 2 (Case 1), contradiction argument with voter-specific MES budgets

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- EJR+ core of MES with voter-specific budgets: consider a terminal run of MES with cost
satisfaction from `(P₀, b)`, `b ≥ 0`. Then there is no project `p` outside the outcome together
with a nonempty group `N' ⊆ N_p` such that, for every `i ∈ N'`, the satisfaction `i` gained
from MES-selected projects plus `c(p)` is at most `|N'| b_i`. -/
theorem mes_ejr_plus_core_individual {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (u : MESState n P) (hrun : MESRun I I.cost ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (hN' : N' ⊆ supporters I p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i u.chosen - voterSatisfaction I I.cost i P₀ +
      I.cost p ≤ (N'.card : ℝ) * b i) : False := by sorry

end MixedPB
