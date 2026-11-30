-- Prove2me | Theorems.hex_0b.hex_fd.Thm_DirectedGlobalMincut_Sampling_cut_polytope_indegree
-- name    : DirectedGlobalMincut.Sampling.cut_polytope_indegree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:37:47.47791+00:00
-- url     : https://prove2.me/theorems/0bfd687c-3e7e-5fff-987a-c8e64e438892
-- title:
--   Lemma 3.1 (b)–(c) force unit in-degree: $h(\delta^-(v))=1$ for $v\ne r$
-- statement:
--   Conditions (b) and (c) of Lemma 3.1 force $h$ to be a fractional in-arborescence.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R_{\ge0}^E$ satisfy
--   $$h(E)=n-1\qquad\text{and}\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S .$$
--   Write $A_v=\{e\in E:\mathrm{head}(e)=v\}$ for the arcs entering $v$. Then
--
--   1. $h(A_v)=1$ for every vertex $v\ne r$;
--   2. $h(e)=0$ for every arc $e$ entering $r$, and for every index $e$ that is not an arc of $G$;
--   3. $h(e)\le1$ for every $e$.
--
--   In the proof of Claim 4.1 the source uses property 1 as a consequence of the flow on $H_T$. Here it follows from the cut condition alone: singleton cuts give $h(A_v)\ge1$, and the budget $n-1$ makes all these inequalities tight. This is the in-degree half of `claim_4_1_converse`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c), p. 3, and the proof of Claim 4.1, p. 6 ('the flow into each non-root vertex is 1 under h'): conditions (b)-(c) alone already force unit in-degree; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem cut_polytope_indegree {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    (∀ v, v ≠ r → ∑ e ∈ G.arcs.filter (fun e => G.head e = v), h e = 1) ∧
    (∀ e, G.head e = r → h e = 0) ∧ (∀ e, e ∉ G.arcs → h e = 0) ∧ (∀ e, h e ≤ 1) := by sorry

end DirectedGlobalMincut.Sampling
