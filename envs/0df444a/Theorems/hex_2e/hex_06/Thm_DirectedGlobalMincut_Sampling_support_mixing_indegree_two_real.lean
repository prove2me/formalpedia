-- Prove2me | Theorems.hex_2e.hex_06.Thm_DirectedGlobalMincut_Sampling_support_mixing_indegree_two_real
-- name    : DirectedGlobalMincut.Sampling.support_mixing_indegree_two_real
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:55:58.311605+00:00
-- url     : https://prove2.me/theorems/2e060b41-9e9d-533c-a41b-9479af10895c
-- title:
--   Fractional: $h(E)=n-1$ and Claim 4.1 $\Rightarrow$ $(\mathbf 1_T+h)(\delta^-(v))=2$ for $v\ne r$
-- statement:
--   A fractional flow $h$ satisfying Lemma 3.1(b) and Claim 4.1 makes $\mathbf 1_T+h$ have fractional in-degree exactly $2$ at every non-root vertex.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$; parallel arcs and loops are allowed. Let $T$ be a spanning $r$-arborescence and $h:E\to\mathbb R_{\ge0}$ with
--
--   - $h(E)=n-1$, and
--   - $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every nonempty $S\subseteq V$ with $r\notin S$.
--
--   Put $g=\mathbf 1_T+h$. Then:
--
--   1. every vertex $v\ne r$ satisfies $$g(\delta^-(\{v\}))=2;$$
--   2. every arc $e$ with $e\in T$ or $h(e)\ne0$ is an arc of $G$, is not a loop, and does not enter $r$.
--
--   These hypotheses hold for the projection $h=g_0|_E$ of any demand-satisfying flow in the support-mixing network: $h(E)=n-1$ because the total positive demand is $n-1$, and the cut condition is Claim 4.1. The statement is the fractional analogue of the counting step that turns Lemma 3.1 into two edge-disjoint arborescences: the total mass $2n-2$ leaves no slack.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2 (p. 6): fractional flow h = g_0|E with h(E) = n-1 (Lemma 3.1(b)) and Claim 4.1 (1_T + h)(delta^-(S)) >= 2; fractional analogue of the 2n-2 counting step of Section 3 (p. 3); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem support_mixing_indegree_two_real {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (hh : ∀ e, 0 ≤ h e) (hE : ∑ e, h e = (n : ℝ) - 1)
    (hc : ∀ S, IsRootedCut r S → 2 ≤ ∑ e ∈ G.enteringArcs S, (incidence T e + h e)) :
    (∀ v, v ≠ r → ∑ e ∈ G.enteringArcs {v}, (incidence T e + h e) = 2) ∧
      ∀ e, (e ∈ T ∨ h e ≠ 0) → e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r := by sorry

end DirectedGlobalMincut.Sampling
