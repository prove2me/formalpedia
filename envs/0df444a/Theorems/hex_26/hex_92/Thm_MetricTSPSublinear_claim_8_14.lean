-- Prove2me | Theorems.hex_26.hex_92.Thm_MetricTSPSublinear_claim_8_14
-- name    : MetricTSPSublinear.claim_8_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:23.013856+00:00
-- url     : https://prove2.me/theorems/2692af13-14c6-45de-9fcb-03c6d1024454
-- title:
--   Claim 8.14: fractional cover of the segment conflict graph, $\tau\le A_H/2+3D_U$
-- statement:
--   **Claim 8.14** of Azarmehr–Behnezhad, in discretized form: the conflict graph of the fragment shortenings has a fractional vertex cover of weight at most $A_H/2+3D_U$.
--
--   **Setting.**
--
--   1. *Tree and distances.* $T$ is a rooted tree on a finite set $V$ (the MST); the edge $\{x,\mathrm{par}(x)\}$ is named by its lower endpoint $x$ and has weight $w(x)=d(x,\mathrm{par}(x))$, where $d$ is a symmetric distance.
--   2. *Dominated shortening.* Fix a segment length $\sigma>0$. The shortening $U$ gives edge $x$ the length $\sigma m(x)\le w(x)$, and its tree distances are dominated: $d_U(u,v)\le d(u,v)$. Write $D_U=\sum_{x\ne\mathrm{root}}\big(w(x)-\sigma m(x)\big)$.
--   3. *Fragments.* The fragments $F_j$ are pairwise disjoint subtrees with top vertices $o_j$.
--   4. *The set $H$.* $H$ is an upward-closed set of edges. Every edge outside $H$ is an edge of some fragment, and for every child $z\notin F_j$ of a vertex $b\in F_j$, the path from $b$ up to $o_j$ lies in $H$.
--   5. *Fragment shortenings.* Fragment $j$ carries a discretized shortening with $N_j(x)$ segments of length $\sigma$ on each of its edges $x$, where $\sigma N_j(x)\le w(x)$. It is admissible: for $v\in F_j$ and $x\notin F_j$, $\sigma\cdot\#\{\text{segments on the path } v\to o_j\}\le d(v,x)$. Write $A_H=\sum_j\sum_{x\in H}\sigma N_j(x)$.
--
--   **Conflict graph** (paper (11)). Segments $s,s'$ of different fragments $j\ne j'$ conflict if there are $u\in F_j$ and $v\in F_{j'}$ such that $s$ is the $i$-th segment on the path from $u$ to $o_j$, $s'$ is the $i'$-th segment on the path from $v$ to $o_{j'}$, and $(i+i')\sigma>d(u,v)$.
--
--   **Claim.** There is $y:\text{segments}\to[0,1]$ with $y_s+y_{s'}\ge1$ for every conflicting pair, and
--   $$\sigma\sum_s y_s\;\le\;\frac{A_H}{2}+3D_U .$$
--
--   Consequently the fractional cover weight $\tau$ used to merge the local fragment solutions is at most $A_H/2+3D_U$. Subtracting twice this bound from the local-weight bound of Claim 8.13 proves Lemma 8.11.
--
--   **Formalization Note** The tree is given by parent pointers (`MTSP814.RTree`), segments are triples $(j,x,k)$ with $k<N_j(x)$ (`MTSP814.allSegs`), and the conflict relation is `MTSP814.Conflict`, all from the published definition module `MTSPR_MATH1`. The discretization needs no extra slack.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, pp.31-32, Claim 8.14 (conflict graph defined in (11))

import Mathlib
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_14 {V ι : Type} [Fintype V] [Fintype ι] (T : MTSP814.RTree V) (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (w : V → ℝ) (hw : ∀ x, x ≠ T.root → w x = d x (T.par x))
    (σ : ℝ) (hσ : 0 < σ) (m : V → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ w x)
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset V) (hF : Pairwise fun i j => Disjoint (F i) (F j)) (o : ι → V)
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset V) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (N : ι → V → ℕ) (hN0 : ∀ j x, (x ∈ F j → x = o j) → N j x = 0)
    (htw : ∀ j x, x ≠ T.root → σ * N j x ≤ w x)
    (hadm : ∀ j, ∀ v ∈ F j, ∀ x ∉ F j, σ * ((∑ y ∈ T.up (o j) v, N j y : ℕ) : ℝ) ≤ d v x) :
    ∃ y : ι × V × ℕ → ℝ, (∀ s, 0 ≤ y s ∧ y s ≤ 1) ∧
      (∀ s ∈ MTSP814.allSegs N, ∀ s' ∈ MTSP814.allSegs N,
        MTSP814.Conflict T d σ F o N s s' → 1 ≤ y s + y s') ∧
      σ * ∑ s ∈ MTSP814.allSegs N, y s ≤
        (∑ j, ∑ x ∈ H, σ * N j x) / 2 + 3 * ∑ x ∈ Finset.univ.erase T.root, (w x - σ * m x) := by sorry

end MetricTSPSublinear
