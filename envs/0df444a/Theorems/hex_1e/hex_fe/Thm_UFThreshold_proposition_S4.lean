-- Prove2me | Theorems.hex_1e.hex_fe.Thm_UFThreshold_proposition_S4
-- name    : UFThreshold.proposition_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:46.557485+00:00
-- url     : https://prove2.me/theorems/1efe4d92-9000-5ab7-91d0-b10714b177bd
-- title:
--   Proposition S4 — isolation implies clustering (corrected: requires $e\in N$)
-- statement:
--   Let $G=(V,E)$ be a graph and $N\subseteq N'\subseteq E$ sets of edges. Let $e\in N$ and let $r\ge0$ and $R$ be real numbers. If $e$ is $(r,R)$-isolated in $N'$, then $e$ is $(2r,R-r)$-clustered in $N$: there is a set $C\subseteq N$ with $e\in C$,
--
--   $$
--   \operatorname{diam}(C)\le 2r,\qquad \operatorname{dist}(N\setminus C,\,C)>R-r.
--   $$
--
--   This links the two residual sequences of Definition S5: it is the induction step of Proposition S7, with $r=d_k/2$ and $R=b_k+d_k/2$.
--
--   Differences from the source:
--   - correction: if e is (r,R)-isolated in N' then e is (2r,R−r)-clustered in N (no hypothesis e ∈ N) → adds the hypothesis e ∈ N; reason: being clustered in N requires e ∈ C ⊆ N (Definition S3.4); with N = ∅, N' = {e} the printed claim fails. The proof's witness C = B_e(r) ∩ N' is not a subset of N; C = B_e(r) ∩ N works
--   - reading: radius r of the annulus B_e(R) \ B_e(r) → 0 ≤ r; reason: r is a distance; for r < 0 no edge is (2r,·)-clustered since dist(e,e) = 0
--   - encoding: edge distance in the line graph, min over pairs → line-graph distance in ℕ∞ (+∞ between components); dist(C,C') > B as 'every pair farther than B' (+∞ for an empty set); reason: Lean convention; same values whenever the paper's distances are defined
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Proposition S4, p. 18

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

namespace UFThreshold

/-- Proposition S4 (arXiv:2602.20238v2, p. 18), corrected: for edge sets `N ⊆ N' ⊆ E`, an edge
`e ∈ N` that is `(r, R)`-isolated in `N'` is `(2r, R - r)`-clustered in `N` (radii `r ≥ 0`). -/
theorem proposition_S4 {V : Type*} (G : SimpleGraph V) (N N' : Set G.edgeSet) (hNN' : N ⊆ N')
    (e : G.edgeSet) (heN : e ∈ N) (r R : ℝ) (hr : 0 ≤ r) (hiso : IsIsolatedIn G N' r R e) :
    IsClusteredIn G N (2 * r) (R - r) e := by sorry

end UFThreshold
