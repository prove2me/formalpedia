-- Prove2me | Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card
-- name    : DirectedGlobalMincut.Sampling.tree_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:03:57.411851+00:00
-- url     : https://prove2.me/theorems/0de3ddd1-3af8-57f4-b1ca-6044099338a2
-- title:
--   A spanning arborescence has $n-1$ arcs, so it crosses any cut at most $n-1$ times
-- statement:
--   A spanning arborescence has $n-1$ arcs.
--
--   Let $T$ be a spanning $r$-arborescence of a digraph $G$ on $n$ vertices. Then
--
--   $$|T|=n-1,$$
--
--   and consequently every vertex set $S$ is entered by at most $n-1$ arcs of $T$: $\mathbf 1_T(\delta^-(S))\le n-1$.
--
--   The second bound is the term $2^{-t}\mathbf 1_{T_0}(\delta^-(S^*))\le2^{-t}(n-1)$ in the proof of Theorem 1.1. The first gives the arc count $|T|+f(E)=2n-2$ of the multigraph $G'$ in Section 3.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1, p. 3: 'E[X] <= q(delta^-(S*)) + 2^{-t}(n-1)' (uses 1_{T_0}(delta^-(S*)) <= |T_0| = n-1), and Section 3, p. 3: 'G' is a graph on exactly 2n-2 multi-edges' (|T| = n-1); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem tree_card {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T.card = n - 1 ∧ ∀ S : Finset (Fin n), (T ∩ G.enteringArcs S).card ≤ n - 1 := by sorry

end DirectedGlobalMincut.Sampling
