-- Prove2me | Theorems.hex_43.hex_98.Thm_DirectedGlobalMincut_Sampling_flow_shortcut
-- name    : DirectedGlobalMincut.Sampling.flow_shortcut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:06:56.717599+00:00
-- url     : https://prove2.me/theorems/439881d4-f59a-5077-b603-4d742fedb645
-- title:
--   Shortcutting conserved internal nodes of an acyclic nonnegative flow
-- statement:
--   Shortcutting conserved internal nodes of an acyclic flow.
--
--   Let $V$ be a finite set with an acyclic relation $R$ (no $R$-cycles), and let $g\colon V\times V\to\mathbb R_{\ge0}$ be a nonnegative flow supported on $R$. Let $I\subseteq V$ be a set of internal nodes at which $g$ is conserved:
--
--   $$\sum_u g(u,v)=\sum_w g(v,w)\qquad(v\in I).$$
--
--   Then there is a nonnegative flow $g'$ with the following properties.
--
--   1. $g'$ avoids $I$, and every pair $(u,w)$ with $g'(u,w)\ne0$ is joined by a nonempty $R$-path.
--   2. $g'$ has the same total inflow and outflow as $g$ at every node outside $I$.
--   3. $g'$ agrees with $g$ on arcs leaving a node $u\notin I$ that has no $R$-arc into $I$.
--
--   The result is the flow obtained by decomposing $g$ into weighted paths and replacing each maximal path segment through $I$ by a single shortcut arc. In the proof of Lemma 4.3 it converts a flow on the compressed network $H'_T$, where segment-tree nodes are internal, into a flow on $H_T$ with direct arcs $y_e\to t_f$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, proof of Lemma 4.3, p. 8: 'one can decompose any flow in the auxiliary network into weighted paths from nodes y_e to sinks t_f ... replacing each weighted path by a single edge (or vice versa) gives the translation'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
namespace DirectedGlobalMincut.Sampling

theorem flow_shortcut {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (hacyc : ∀ v, ¬ Relation.TransGen R v v)
    (g : V → V → ℝ) (h0 : ∀ u w, 0 ≤ g u w) (hsupp : ∀ u w, g u w ≠ 0 → R u w)
    (I : Finset V) (hc : ∀ v ∈ I, ∑ u, g u v = ∑ w, g v w) :
    ∃ g' : V → V → ℝ, (∀ u w, 0 ≤ g' u w) ∧
      (∀ u w, g' u w ≠ 0 → u ∉ I ∧ w ∉ I ∧ Relation.TransGen R u w) ∧
      (∀ x, x ∉ I → ∑ u, g' u x = ∑ u, g u x) ∧
      (∀ x, x ∉ I → ∑ w, g' x w = ∑ w, g x w) ∧
      (∀ u w, u ∉ I → (∀ x ∈ I, ¬ R u x) → g' u w = g u w) := by sorry

end DirectedGlobalMincut.Sampling
