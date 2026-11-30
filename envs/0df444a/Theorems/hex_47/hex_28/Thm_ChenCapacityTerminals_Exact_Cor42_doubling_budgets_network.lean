-- Prove2me | Theorems.hex_47.hex_28.Thm_ChenCapacityTerminals_Exact_Cor42_doubling_budgets_network
-- name    : ChenCapacityTerminals.Exact.Cor42.doubling_budgets_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:35:01.232136+00:00
-- url     : https://prove2.me/theorems/4728e547-532d-5405-a7bd-51c6cede2c8c
-- title:
--   Corollary 4.2: doubling budgets succeed by $p<4M$ with total test size $O(M\log M+nM)$
-- statement:
--   This is the budget accounting in the proof of Corollary 4.2 of the source, stated on the mission's network type with the corollary's masses $b(v)=1+\deg^-(v)$. The proof reads: "Try budgets $p=1,2,4,\ldots$ ... At a scale with $L\le\lambda<U$ we have $U\le2\lambda$. The test therefore succeeds as soon as $p\ge2R$, since $f(X)\ge\lambda b(X)/R$ for all $X$ ... The cost at one budget is $\tilde O(M+np)$; since $1\le R\le M$, the geometric budgets have the claimed total size."
--
--   Let $G$ be a directed network with $n$ vertices, $m$ arc records, $M=n+m$ and cut function $f$. Fix a root $r$, and let $S$ be an optimal rooted sink side with value $\lambda=f(S)>0$. Put $b(v)=1+\deg^-(v)$, and let $0<L\le\lambda$. Then there is a real $R$ with:
--   1. $1\le R\le M$ and $\lambda\,b(X)\le R\,f(X)$ for every rooted sink side $X$ (indeed $R=\max_X\lambda b(X)/f(X)$ works);
--   2. a first doubling budget $p=2^j$ with $p\ge2R$, all earlier budgets below $2R$, and $p<4M$;
--   3. at that budget, the uncontracted graph is conditioned at rate $U/p$ with $U=2L$:
--   $$
--   \frac{2L}{p}\,b(X)\le f(X)\quad\text{for every rooted sink side }X;
--   $$
--   4. the total size of the tests up to that budget is bounded:
--   $$
--   \sum_{i=0}^{j}\bigl(M+n\,2^i\bigr)\le(\log_2M+3)\,M+8\,n\,M .
--   $$
--
--   **Formalization Note.** $M$ is `G.size`, $n$ is `G.vertices.card`, and $b(X)$ is `mass b X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Corollary 4.2: 'Try budgets p = 1, 2, 4, ... The test therefore succeeds as soon as p >= 2R ... The cost at one budget is O~(M + np); since 1 <= R <= M, the geometric budgets have the claimed total size.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem doubling_budgets_network (G : Network) (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) (L : ℝ) (hL : 0 < L) (hLl : L ≤ cut G S) :
    -- masses b(v) = 1 + deg⁻(v), λ = f(S), M = n + m
    let b : ℕ → ℕ := fun v => 1 + indegree G v
    -- R = max λ b(X) / f(X) lies in [1, M] and bounds every rooted ratio ...
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ G.size ∧
      (∀ X, RootSide G r X → cut G S * (mass b X : ℝ) ≤ R * cut G X) ∧
      -- ... the doubling budgets first reach p = 2^j ≥ 2R with 2^j < 4M ...
      ∃ j : ℕ, 2 * R ≤ (2:ℝ) ^ j ∧ (∀ i < j, (2:ℝ) ^ i < 2 * R) ∧ (2:ℝ) ^ j < 4 * G.size ∧
        -- ... where the uncontracted graph is conditioned at rate U/p with U = 2L ...
        (∀ X, RootSide G r X → (2 * L / (2:ℝ) ^ j) * (mass b X : ℝ) ≤ cut G X) ∧
        -- ... and the test sizes M + n p over budgets p = 1, 2, ..., 2^j total O(M log M + n M)
        ((Finset.range (j + 1)).sum fun i => (G.size : ℝ) + G.vertices.card * (2:ℝ) ^ i) ≤
          (Real.logb 2 G.size + 3) * G.size + 8 * G.vertices.card * G.size := by sorry

end ChenCapacityTerminals.Exact.Cor42
