-- Prove2me | Theorems.hex_30.hex_4c.Thm_DirectedGlobalMincut_Sampling_support_mixing_indegree_two
-- name    : DirectedGlobalMincut.Sampling.support_mixing_indegree_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:24:59.070518+00:00
-- url     : https://prove2.me/theorems/304cd84d-a7f3-5b06-abc4-f8c6661ab0bf
-- title:
--   Lemma 3.1(b,c) $\Rightarrow$ $\mathbf 1_T+f$ has in-degree exactly $2$ at every $v\ne r$
-- statement:
--   In the multigraph $G'=\mathbf 1_T+f$ of Lemma 3.1, every non-root vertex has in-degree exactly $2$.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$; parallel arcs and loops are allowed. Let $T$ be a spanning $r$-arborescence, and let $f:E\to\mathbb Z_{\ge0}$ be an integral flow satisfying conditions (b) and (c) of Lemma 3.1:
--
--   - (b) $f(E)=n-1$;
--   - (c) $(\mathbf 1_T+f)(\delta^-(S))\ge2$ for every nonempty $S\subseteq V$ with $r\notin S$.
--
--   Let $G'$ be the multigraph with arc multiplicities $g=\mathbf 1_T+f$. Then:
--
--   1. every vertex $v\ne r$ satisfies $$g(\delta^-(\{v\}))=2;$$
--   2. every arc $e$ with $g(e)>0$ (that is, $e\in T$ or $f(e)\ne0$) is an arc of $G$, is not a loop, and does not enter $r$.
--
--   This is the counting fact behind the step "since $G'$ has exactly $2n-2$ multi-edges, $G'$ is in fact a union of two edge-disjoint $r$-arborescences". Condition (c) on singletons forces in-degree at least $2$ at each of the $n-1$ non-root vertices. The total multiplicity is $|T|+f(E)=2n-2$, so there is no slack: no multiplicity can sit on loops, on arcs into the root, or outside $G$, and every in-degree is exactly $2$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 3 (p. 3): 'Since Lemma 3.1(b) implies that G' is a graph on exactly 2n-2 multi-edges, G' is in fact a union of two edge disjoint r-arborescences'; counting consequence of Lemma 3.1(b),(c) for G' = 1_T + f; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem support_mixing_indegree_two {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hf : ∑ e, f e = n - 1)
    (hc : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    (∀ v, v ≠ r → ∑ e ∈ G.enteringArcs {v}, ((if e ∈ T then 1 else 0) + f e) = 2) ∧
      ∀ e, (e ∈ T ∨ f e ≠ 0) → e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r := by sorry

end DirectedGlobalMincut.Sampling
