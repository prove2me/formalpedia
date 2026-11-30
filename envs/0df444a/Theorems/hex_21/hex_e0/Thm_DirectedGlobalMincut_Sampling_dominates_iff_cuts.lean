-- Prove2me | Theorems.hex_21.hex_e0.Thm_DirectedGlobalMincut_Sampling_dominates_iff_cuts
-- name    : DirectedGlobalMincut.Sampling.dominates_iff_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:39.858444+00:00
-- url     : https://prove2.me/theorems/21e0e1e4-d2d8-5b05-b0a2-22360b4ce18f
-- title:
--   $q$ dominates a point of $\mathcal A_r$ iff $q\ge0$ and $q(\delta^{in}(S))\ge1$ for all rooted cuts
-- statement:
--   Cut characterization of the domination hypothesis.
--
--   Let $G$ be a directed graph with root $r$ and let $q\in\mathbb R^E$. Then $q$ is nonnegative and dominates some point of the arborescence polytope $\mathcal A_r$ (i.e. $q\ge x$ for some $x\in\mathcal A_r$) if and only if $q\ge0$ and every rooted cut has $q$-weight at least one:
--
--   $$\big(q\ge0\ \wedge\ \exists x\in\mathcal A_r:\ x\le q\big)\iff\big(q\ge0\ \wedge\ \forall S\ne\emptyset,\ r\notin S:\ q(\delta^{\mathrm{in}}(S))\ge1\big).$$
--
--   Lemma 2.2 (Marginal Contraction) and Lemma 3.1 (Support Mixing Flow) of the source both assume that $q$ dominates a point of $\mathcal A_r$. This statement turns that hypothesis into checkable cut inequalities. In the application $q=w/L$ with $L\le\lambda$, it holds because every rooted cut has weight at least $\lambda\ge L$. This is the description of the dominant $\mathcal A_r+\mathbb R^E_{\ge0}$ of the arborescence polytope.
--
--   **Formalization Note** `Dominates G r q` is the published predicate $q\ge0\wedge\exists x\in\mathcal A_r,\ x\le q$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 and Lemma 3.1, pp. 2-4: the hypothesis 'a nonnegative vector q dominating some x in A_r'; characterized by rooted-cut inequalities (the dominant of the arborescence polytope, Edmonds/Fulkerson); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem dominates_iff_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) :
    Dominates G r q ↔ (∀ e, 0 ≤ q e) ∧ ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, q e := by sorry

end DirectedGlobalMincut.Sampling
