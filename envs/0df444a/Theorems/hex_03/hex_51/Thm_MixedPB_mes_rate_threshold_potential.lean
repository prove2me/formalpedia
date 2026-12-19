-- Prove2me | Theorems.hex_03.hex_51.Thm_MixedPB_mes_rate_threshold_potential
-- name    : MixedPB.mes_rate_threshold_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:10:56.293592+00:00
-- url     : https://prove2.me/theorems/035184dc-4539-51bb-acf2-35603cc9589f
-- title:
--   MES rate-threshold potential: $\sum_{i\in N_q}\min(\max(0,b_i-\rho u_i),\rho\mu(q))<c(q)$
-- statement:
--   **MES rate-threshold potential (an aggregate form of the MES core lemma).**
--
--   Let MES with satisfaction function $\mu\ge0$ start from a pre-selected set $P_0$ with initial budgets $b_i\ge0$ and run, under any tie-breaking, until no project is affordable. Let $W$ be the final outcome. For a voter $i$ write
--   $$
--   u_i=\sum_{p\in W\cap A_i}\mu(p)-\sum_{p\in P_0\cap A_i}\mu(p)
--   $$
--   for the satisfaction MES adds to $i$. Let $q\notin W$ and let $N_q$ be the set of its supporters. Then for every rate $\rho\ge0$,
--   $$
--   \sum_{i\in N_q}\min\Bigl(\max\bigl(0,\;b_i-\rho\,u_i\bigr),\;\rho\,\mu(q)\Bigr)\;<\;c(q).
--   $$
--
--   Taking $\rho=c(q)/(|S|\,\mu(q))$ and keeping only a subgroup $S\subseteq N_q$ recovers the MES core lemma: some $i\in S$ has $|S|\,b_i<|S|\rho\,u_i+c(q)$. The inequality holds for all rates simultaneously and for the whole supporter set at once, so it can also handle voters with very different budgets and gains.
--
--   **Formalization Note** The run is the platform's `MESRun` relation (any tie-breaking) from the state $\langle P_0,b\rangle$; $u_i$ is the difference of `voterSatisfaction` values.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 4 / Appendix B: Method of Equal Shares (Definition 5) and the EJR+ argument in the proofs of Theorems 1 and 3.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem mes_rate_threshold_potential {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (P₀ : Finset P) (b : Fin n → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u)
    (hterm : MESTerminal I u) (p : P) (hp : p ∉ u.chosen) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∑ i ∈ supporters I p, min (max 0 (b i - ρ *
      (voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i P₀))) (ρ * μ p)
      < I.cost p := by sorry

end MixedPB
