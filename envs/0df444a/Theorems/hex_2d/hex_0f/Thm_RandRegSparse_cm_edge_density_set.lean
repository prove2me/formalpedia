-- Prove2me | Theorems.hex_2d.hex_0f.Thm_RandRegSparse_cm_edge_density_set
-- name    : RandRegSparse.cm_edge_density_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:59.995827+00:00
-- url     : https://prove2.me/theorems/2d0fc2de-148b-5488-93bd-852a99fb6d73
-- title:
--   Edge density of a fixed set in $G(n,d)$
-- statement:
--   Let $G(n,d)$ be the configuration model: each of the $n$ vertices carries $d$ half-edges, and the $nd$ half-edges are paired by a uniformly random perfect matching $M$. For a vertex set $Z \subseteq [n]$ let $e_M(Z,Z)$ be the number of half-edges at $Z$ whose partner is also at $Z$; thus $e_M(Z,Z) = 2\,e(Z)$, where $e(Z)$ is the number of edges (with multiplicity, loops included) spanned by $Z$.
--
--   Let $d \ge 1$, $n \ge 1$, $i \ge 0$, and let $Z$ be a fixed vertex set with $4|Z| \le n$. Then
--   $$
--   \Pr_M\big[e(Z) \ge i\big] = \Pr_M\big[e_M(Z,Z) \ge 2i\big] \le \exp\Big(\frac{4 d |Z|^2}{n}\Big) \cdot \frac{1}{i!}\Big(\frac{d\,|Z|^2}{n}\Big)^{i}.
--   $$
--
--   This is a Poisson-type tail bound: the number of edges inside a set of $z$ vertices is approximately Poisson with mean about $d z^2/(2n)$. Combined with a union bound over all sets of a given size, it shows that small sets of a random regular graph are sparse and that short cycles are rare.
--
--   **Formalization Note** The configuration model is `AFIsingKS.Matching n d` with the uniform probability `AFIsingKS.cmProb`, and $e_M(Z,Z)$ is `RandRegSparse.cmEdgeCount M Z Z`. If $nd$ is odd the probability is $0$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs (EC 2026), arXiv:2606.14995v2, https://arxiv.org/abs/2606.14995, Appendix B (sequential-revealing estimates of the type used in Lemmas B.1-B.2, pp. 38-40); first-moment input for the density estimates in the direct proof of Theorem 4.3(a), p. 16.

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Edge density of a fixed set** in the configuration model `G(n, d)`: for a vertex set `Z`
with `4|Z| ≤ n`, the probability that `Z` spans at least `i` edges (`cmEdgeCount M Z Z`, which
counts ordered half-edge pairs, is at least `2i`) is at most
`exp(4 d |Z|² / n) (d |Z|² / n)^i / i!`. -/
theorem cm_edge_density_set {n d : ℕ} (Z : Finset (Fin n)) (i : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hz : 4 * Z.card ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => 2 * i ≤ cmEdgeCount M Z Z) ≤
      Real.exp (4 * d * (Z.card : ℝ) ^ 2 / n) * (d * (Z.card : ℝ) ^ 2 / n) ^ i /
        (i.factorial : ℝ) := by sorry

end RandRegSparse
