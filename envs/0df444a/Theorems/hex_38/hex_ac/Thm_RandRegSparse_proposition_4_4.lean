-- Prove2me | Theorems.hex_38.hex_ac.Thm_RandRegSparse_proposition_4_4
-- name    : RandRegSparse.proposition_4_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:45:31.171201+00:00
-- url     : https://prove2.me/theorems/38ac1a8b-51d5-503f-a156-3c3a61fde4de
-- title:
--   Proposition 4.4 — few isolated vertices and a near-perfect matching of $G(n,d)[\mathrm{supp}(D)]$
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$. For every $\delta>0$ there are $\eta>0$ and $N$ with the following property. Take $n\ge N$, an integer $d\ge(1+\delta)\log n/\log(1/q)$ with $nd$ even, and a demand realization whose support $V=\mathrm{supp}(D)$ has $|V|\ge(1-\eta)np$. Let $G\sim G(n,d)$ and let $I$ be the set of isolated vertices of $G[V]$. Then
--   $$P_G\{|I|\ge1\}\le E_G[|I|]\le n^{-\delta/8}\quad(4.3)$$
--   and
--   $$P_G\Bigl\{\mu(G[V])=\Bigl\lfloor\frac{|V\setminus I|}2\Bigr\rfloor\Bigr\}\ge1-n^{-1-\delta/8}.\quad(4.4)$$
--
--   Differences from the source:
--   - reading: "Fix any sufficiently large n. For any constant δ > 0, there exists η > 0" → ∀ δ > 0, ∃ η > 0, ∃ N, ∀ n ≥ N; reason: the proof needs n large depending on δ (log d/d ≤ p/28, p. 20)
--   - encoding: G ∼ G(n,d) for every n → n restricted to Even (n*d); reason: G(n,d) is defined only for nd even (Definition 4.2, p. 16); the published type is empty otherwise
--   - encoding: configuration-model multigraph G → its simple graph AFIsingKS.toGraph M; reason: self-loops and multi-edges do not affect matchings (p. 16)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Proposition 4.4, p. 17

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Proposition 4.4** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Proposition 4.4, p. 17). For any constant `δ > 0` there is `η > 0` such
that, for all sufficiently large `n`, for any demand realization `D ∼ D_p` with
`|supp(D)| ≥ (1 − η)np`, the random `G ∼ G(n, d)` with `d ≥ (1 + δ) log n/log(1/q)` satisfies,
with `I` the set of isolated vertices of `G[supp(D)]`,
(4.3) `P_G{|I| ≥ 1} ≤ E_G[|I|] ≤ n^{−δ/8}`, and
(4.4) `P_G{µ(G[supp(D)]) = ⌊|supp(D) \ I|/2⌋} ≥ 1 − n^{−1−δ/8}`.

**Formalization Note.** `V = supp(D)` is any set with `|V| ≥ (1 − η)np` (only the graph is random).
The printed "Fix any sufficiently large n" is read as `∃ N, ∀ n ≥ N` after `δ` and `η` (the proof,
p. 20, takes `n` large depending on `δ`). `G(n, d)` needs `nd` even. The graph is
`AFIsingKS.toGraph M`; `µ` is `TuranMatching.Clique.matchingNumber`; `⌊·/2⌋` is natural division. -/
theorem proposition_4_4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
      ∀ V : Finset (Fin n), (1 - η) * n * p ≤ (V.card : ℝ) →
        (AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
              1 ≤ (isolatedSet (AFIsingKS.toGraph M) V).card) ≤
            AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
              ((isolatedSet (AFIsingKS.toGraph M) V).card : ℝ)) ∧
          AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
              ((isolatedSet (AFIsingKS.toGraph M) V).card : ℝ)) ≤ (n : ℝ) ^ (-δ / 8)) ∧
        1 - (n : ℝ) ^ (-1 - δ / 8) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          TuranMatching.Clique.matchingNumber ((AFIsingKS.toGraph M).induce (V : Set (Fin n))) =
            (V \ isolatedSet (AFIsingKS.toGraph M) V).card / 2) := by sorry

end RandRegSparse
