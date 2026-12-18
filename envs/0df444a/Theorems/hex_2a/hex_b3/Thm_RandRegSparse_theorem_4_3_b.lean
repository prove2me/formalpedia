-- Prove2me | Theorems.hex_2a.hex_b3.Thm_RandRegSparse_theorem_4_3_b
-- name    : RandRegSparse.theorem_4_3_b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:43:32.212959+00:00
-- url     : https://prove2.me/theorems/2ab37d80-efc8-5d49-b64c-cb9b075e642d
-- title:
--   Theorem 4.3(b) — random regular graphs have loss $O(n^{-\delta/8})$ at $d\ge(1+\delta)\log n/\log(1/q)$
-- statement:
--   This is part (b) (the constant-loss regime) of Theorem 4.3.
--
--   Fix $p\in(0,1)$ and write $q=1-p$. Each of the $n$ nodes of a graph $G$ on $[n]$ survives independently with probability $p$; $L(G)=2\,[\mathbb M(K_n)-\mathbb M(G)]$ is the matching loss of $G$, where $\mathbb M(H)$ is the expected size of a maximum matching of the subgraph of $H$ induced by the surviving nodes. Let $G\sim\mathcal G(n,d)$ be the random $d$-regular (multi)graph of the configuration model: the $nd$ half-edges are paired uniformly at random, and loops and multiple edges are removed.
--
--   For every $\delta>0$ there are a constant $C>0$ and an $N$ such that for all $n\ge N$ and every integer $d$ with $nd$ even and
--
--   $$
--   d\ \ge\ \frac{(1+\delta)\log n}{\log(1/q)},
--   $$
--
--   we have
--
--   $$
--   \mathbb E_G\,[L(G)]\ \le\ C\,n^{-\delta/8}\qquad\text{and}\qquad \mathbb P_G\big\{L(G)\le n^{-\delta/16}\big\}\ \ge\ 1-C\,n^{-\delta/16}.
--   $$
--
--   So once the degree exceeds the threshold $\log n/\log(1/q)$ by a constant factor, a random regular graph loses only a vanishing amount of matching compared with the complete graph.
--
--   **Formalization Note.** $\mathcal G(n,d)$ is the uniform pairing `AFIsingKS.Matching n d` of the sockets `Fin n × Fin d`, with expectation `cmE` and probability `cmProb`; it exists only when $nd$ is even. $L(G)$ is `SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)`. The $O(\cdot)$ constants are one constant $C$ chosen with $N$ before $n$ and $d$, and there is no upper bound on $d$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs (EC 2026), arXiv:2606.14995v2, https://arxiv.org/abs/2606.14995, p. 16, Theorem 4.3(b), eq. (4.2)

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Theorem 4.3(b)** (Li, Niu, Wei and Xu, arXiv:2606.14995v2, Theorem 4.3(b), p. 16). -/
theorem theorem_4_3_b (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
            SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)) ≤
          C * (n : ℝ) ^ (-δ / 8) ∧
        1 - C * (n : ℝ) ^ (-δ / 16) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ (n : ℝ) ^ (-δ / 16)) := by sorry

end RandRegSparse
