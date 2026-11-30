-- Prove2me | Theorems.hex_43.hex_4d.Thm_MetricTSPSublinear_hanging_height
-- name    : MetricTSPSublinear.hanging_height
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:04.888733+00:00
-- url     : https://prove2.me/theorems/434d5443-8bd0-576e-8856-2301afb1531f
-- title:
--   Hanging subtrees of $T^*\langle S\cup N\rangle$ have height at most $r$
-- statement:
--   The height bound for hanging subtrees in the proof of Lemma 8.1 of Azarmehr–Behnezhad (Section 8): "We compare the local solutions with the core and the subtrees of $T^*$ hanging from $T^*\langle S\cup N\rangle$. Observe that each hanging subtree has height at most $r$, due to the fact that $N$ is an $r$-net and $T^*$ is dominated by the metric."
--
--   **Setting.**
--
--   1. $d$ is a distance function on $V=\{0,\dots,n-1\}$. $E$ is an edge set (the tree $T$) with weights $w'\ge0$ on $E$ (the shortening $T^*$).
--   2. Domination: $d_{T^*}(u,v)\le d(u,v)$ for all $u,v$.
--   3. $S,N\subseteq V$, where $N$ covers $V$ at radius $r$: every $v$ has some $u\in N$ with $d(v,u)\le r$.
--   4. $T^*\langle S\cup N\rangle$ is the hull of $S\cup N$: the edges on tree paths between points of $S\cup N$.
--
--   **Claim.** For every vertex $v$ and every $x\in S\cup N$, the edges of the $v$–$x$ path outside the hull have total weight at most $r$:
--   $$\sum_{e\in P(v,x)\setminus T\langle S\cup N\rangle}w'(e)\;\le\;r .$$
--
--   The edges of $P(v,x)$ outside the hull form the path from $v$ up to the point where its hanging subtree attaches to $T^*\langle S\cup N\rangle$, and the bound holds for every terminal $x$. So the claim says that every hanging subtree has height at most $r$.
--
--   **Formalization Note** Paths are given by separating edges (`pathEdges`). No tree hypothesis is needed. The hull is the published `hull E (S ∪ N)`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8, proof of Lemma 8.1, 'each hanging subtree has height at most r' (p.25)

import Mathlib
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull

namespace MetricTSPSublinear

theorem hanging_height {n : ℕ} (d : Fin n → Fin n → ℝ) (E : Finset (Sym2 (Fin n))) (w' : Sym2 (Fin n) → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w' e) (hdom : ∀ u v, treeDist E w' u v ≤ d u v)
    (S N : Finset (Fin n)) (r : ℝ) (hN : ∀ v, ∃ u ∈ N, d v u ≤ r) (v x : Fin n) (hx : x ∈ S ∪ N) :
    ∑ e ∈ pathEdges E v x \ hull E (S ∪ N), w' e ≤ r := by sorry

end MetricTSPSublinear
