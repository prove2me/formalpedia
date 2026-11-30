-- Prove2me | Theorems.hex_0a.hex_41.Thm_DirectedGlobalMincut_Sampling_global_min_cut_extremal_separating
-- name    : DirectedGlobalMincut.Sampling.global_min_cut_extremal_separating
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:04.44016+00:00
-- url     : https://prove2.me/theorems/0a41a9cc-0407-41f2-a9bc-953540bc236b
-- title:
--   Smallest and largest global min cuts containing $X$ and avoiding $u$
-- statement:
--   Smallest and largest global minimum cuts separating a vertex set from a vertex.
--
--   Let $G=(V,E)$ be a digraph with nonnegative arc weights $w$. Let $X\subseteq V$ be nonempty and $u\in V$. Suppose some global minimum cut $S$ satisfies $X\subseteq S$ and $u\notin S$. Then there are global minimum cuts $S_0,S_1$ with $X\subseteq S_0,S_1$ and $u\notin S_0,S_1$ such that every global minimum cut $S$ with $X\subseteq S$ and $u\notin S$ satisfies
--   $$S_0\subseteq S\subseteq S_1 .$$
--
--   Any two such cuts share $X$, and their union misses $u$, so they cross and uncross (`global_min_cuts_uncross`). $S_0$ is the intersection of all of them and $S_1$ is the union. With $u=r$ this is the global analogue of `rooted_min_cut_extremal_set`. It describes the global minimum cuts avoiding $r$, which are the ones handled by sampling in $G$ in Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (global minimum cuts, p. 2); smallest and largest global minimum cuts separating a nonempty set X from a vertex u, via uncrossing; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cut_extremal_separating {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (X : Finset (Fin n)) (hX : X.Nonempty) (u : Fin n)
    (hex : ∃ S, IsMinimumCut G w S ∧ X ⊆ S ∧ u ∉ S) :
    ∃ S₀ S₁, (IsMinimumCut G w S₀ ∧ X ⊆ S₀ ∧ u ∉ S₀) ∧ (IsMinimumCut G w S₁ ∧ X ⊆ S₁ ∧ u ∉ S₁) ∧
      ∀ S, IsMinimumCut G w S → X ⊆ S → u ∉ S → S₀ ⊆ S ∧ S ⊆ S₁ := by sorry

end DirectedGlobalMincut.Sampling
