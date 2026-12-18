-- Prove2me | Theorems.hex_28.hex_14.Thm_RandRegSparse_cm_no_big_cut
-- name    : RandRegSparse.cm_no_big_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:38:06.375564+00:00
-- url     : https://prove2.me/theorems/281419c7-c686-5f00-9f91-fc2ac2ad1e18
-- title:
--   No big cut in $G(n,d)$: $\Pr[\exists X,Y,\ e(X,Y)=0] \le e^{-16\log^2 n}$
-- statement:
--   This is a quantitative form of the *no big cut* property of random regular graphs.
--
--   Let $G(n,d)$ be the configuration model: each of the $n$ vertices carries $d$ half-edges and the $nd$ half-edges are paired by a uniformly random perfect matching $M$. For vertex sets $X, Y \subseteq [n]$ write $e_M(X,Y)$ for the number of half-edges at $X$ paired with a half-edge at $Y$. Let $n, d, K$ be natural numbers with
--   $$
--   e^2 \le d \le n, \qquad \frac{8 n \log d}{d} \le K \le n .
--   $$
--   Then
--   $$
--   \Pr_{M}\Big[\exists\, X, Y \subseteq [n] \text{ disjoint with } |X|, |Y| \ge K \text{ and } e_M(X,Y) = 0\Big] \le \exp\big(-16 (\log n)^2\big).
--   $$
--
--   In words: with overwhelming probability every two disjoint vertex sets of linear size (relative to $n\log d/d$) are joined by an edge. This expansion property is used to rule out large independent sets after vertex deletion in the proof of Theorem 4.3.
--
--   **Formalization Note** The configuration model is `AFIsingKS.Matching n d` with the uniform probability `AFIsingKS.cmProb`, and $e_M(X,Y)$ is `RandRegSparse.cmEdgeCount M X Y`. If $nd$ is odd there is no perfect matching and the probability is $0$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs (EC 2026), arXiv:2606.14995v2, https://arxiv.org/abs/2606.14995, Appendix B, Lemma B.2 (No Big Cut), p. 40. Quantitative variant (threshold 8n log d/d and explicit tail) used in the direct proof of Theorem 4.3(a), p. 16.

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **No big cut** (quantitative form of Lemma B.2 of Li, Niu, Wei and Xu, arXiv:2606.14995v2,
p. 32): in the configuration model `G(n, d)` with `e² ≤ d ≤ n`, two disjoint vertex sets of
size at least `K ≥ 8 n log d / d` with no edge between them exist with probability at most
`exp(-16 (log n)²)`. -/
theorem cm_no_big_cut {n d K : ℕ} (hd : Real.exp 2 ≤ (d : ℝ)) (hdn : (d : ℝ) ≤ n)
    (hK : 8 * n * Real.log d / d ≤ (K : ℝ)) (hKn : K ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0) ≤
      Real.exp (-(16 * Real.log n ^ 2)) := by sorry

end RandRegSparse
