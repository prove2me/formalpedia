-- Prove2me | Theorems.hex_33.hex_35.Thm_MixedPB_mes_never_selects_unaffordable_project
-- name    : MixedPB.mes_never_selects_unaffordable_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:41:02.771962+00:00
-- url     : https://prove2.me/theorems/33358623-1ed0-5cdb-bd32-d4935a879f20
-- title:
--   MES never buys a project its supporters cannot afford
-- statement:
--   **MES never buys a project whose supporters cannot afford it at the start.**
--
--   Let $\mu$ be a nonnegative satisfaction function, $P_0$ a set of pre-selected projects and $b=(b_i)_{i\in N}$ a nonnegative initial MES budget profile. Let $P^*$ be the outcome of any terminal MES run (any tie-breaking) started from $P_0$ with budgets $b$. Let $q\notin P_0$ be a project whose supporters $N_q$ together hold less than its cost:
--   $$
--   \sum_{i\in N_q} b_i < c(q).
--   $$
--   Then:
--
--   1. $q\notin P^*$;
--   2. consequently, for every voter $i\in N_q$ and every $\beta$ with
--   $$
--   c(A_i\cap P^*)+c(q)\le \beta\,\frac{B}{n},
--   $$
--   the outcome $P^*$ violates $\beta$-budget EJR+ (witnessed by the group $N'=\{i\}$ and the project $q$).
--
--   This is the step "$i'$ cannot afford $p^*$" in Case 1 of the proof of Proposition 10 (Appendix F), where a voter $i'$ whose MES budget $b_{i'}$ is below the Value-Based budget $b^V_{i'}$ is given a private project $p^*$ of cost $b_{i'}+\varepsilon$. Since voter budgets only decrease along an MES run, the supporters of $q$ can never pay for it, and a lone supporter of $q$ then witnesses the EJR+ violation.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix F, proof of Proposition 10, Case 1 ("i' cannot afford p*" and the resulting EJR+ violation with N' = {i'})

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_never_selects_unaffordable_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (pre Pstar : Finset P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hmes : IsMESOutcome I μ pre b Pstar) (q : P) (hq : q ∉ pre)
    (hfunds : ∑ i ∈ supporters I q, b i < I.cost q) :
    q ∉ Pstar ∧
      ∀ (i : Fin n) (β : ℝ), q ∈ I.approvals i →
        costSatisfaction I i Pstar + I.cost q ≤ β * I.budget / (n : ℝ) →
        ¬ EJRPlus I β Pstar := by sorry

end MixedPB
