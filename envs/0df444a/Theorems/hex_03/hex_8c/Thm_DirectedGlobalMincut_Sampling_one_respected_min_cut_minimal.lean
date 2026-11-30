-- Prove2me | Theorems.hex_03.hex_8c.Thm_DirectedGlobalMincut_Sampling_one_respected_min_cut_minimal
-- name    : DirectedGlobalMincut.Sampling.one_respected_min_cut_minimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:47:44.684827+00:00
-- url     : https://prove2.me/theorems/038c2619-b0a4-51fe-8fd8-926715e2e803
-- title:
--   Unique smallest rooted min cut containing $v$ that is 1-respected by $T$
-- statement:
--   The smallest 1-respected rooted minimum cut containing a given vertex.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative weights $w$, let $T$ be a spanning $r$-arborescence, and let $v\in V$. Suppose some rooted minimum cut containing $v$ is 1-respected by $T$. Then there is a rooted minimum cut $S_0$ such that
--
--   1. $v\in S_0$ and $S_0$ is 1-respected by $T$;
--   2. $S_0\subseteq S$ for every rooted minimum cut $S$ that contains $v$ and is 1-respected by $T$.
--
--   $S_0$ is the intersection of all such cuts. It is again a 1-respected rooted minimum cut because these cuts are closed under intersection (`one_respected_min_cuts_lattice`), and all of them contain $v$. Canonical cuts of this kind make cut recovery (Theorem 2.1) well defined: when $T$ 1-respects some rooted minimum cut through the arc $e$, a canonical answer is the smallest such cut containing the head of $e$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 2.1 (Cut recovery, [CLN+22, Theorem 2.7]), p. 2: for each vertex v, the rooted minimum cuts containing v that are 1-respected by T have a unique inclusion-minimal member; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respected_min_cut_minimal {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n)
    (hex : ∃ S, IsRootedMinimum G w r S ∧ OneRespects G T S ∧ v ∈ S) :
    ∃ S₀, IsRootedMinimum G w r S₀ ∧ OneRespects G T S₀ ∧ v ∈ S₀ ∧
      ∀ S, IsRootedMinimum G w r S → OneRespects G T S → v ∈ S → S₀ ⊆ S := by sorry

end DirectedGlobalMincut.Sampling
