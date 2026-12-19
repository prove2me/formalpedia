-- Prove2me | Theorems.hex_14.hex_73.Thm_MixedPB_mes_anonymous
-- name    : MixedPB.mes_anonymous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:53:15.759495+00:00
-- url     : https://prove2.me/theorems/14733fa9-7d9d-5753-af5d-7ae8a49c7009
-- title:
--   MES is anonymous
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters and projects, with the same costs, whose ballots differ by a relabeling of the voters: $A'_i=A_{\tau(i)}$ for a permutation $\tau$ of $N$. Let $\mu$ be any satisfaction function, $P_0$ a pre-selected set and $(b_i)_{i\in N}$ initial voter budgets. Then, for every $T$,
--   $$
--   T \text{ is an MES outcome on } I' \text{ from } P_0 \text{ with budgets } (b_{\tau(i)})_i \iff T \text{ is an MES outcome on } I \text{ from } P_0 \text{ with budgets } (b_i)_i ,
--   $$
--   for every tie-breaking. In other words, MES is **anonymous**: if every voter keeps their ballot and their initial budget and only the names change, the set of possible outcomes stays the same.
--
--   Combined with a pre-allocation method that is itself anonymous (it assigns budgets as a function of each voter's ballot), the mixed rules built from MES treat voters symmetrically.
--
--   **Formalization Note** The relabeling is `τ : Fin n ≃ Fin n` with `I'.approvals i = I.approvals (τ i)`; outcomes are `IsMESOutcome I μ P₀ b T`, retaining all tie-breakings.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares) and Section 7.2 (MES for general satisfaction functions).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem mes_anonymous {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) :
    IsMESOutcome I' μ P₀ (fun i => b (τ i)) T ↔ IsMESOutcome I μ P₀ b T := by sorry

end MixedPB
