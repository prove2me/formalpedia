-- Prove2me | Theorems.hex_06.hex_38.Thm_GirthBethe_Sharp_nonbacktracking_walk_isPath_of_lt_girth
-- name    : GirthBethe.Sharp.nonbacktracking_walk_isPath_of_lt_girth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:53:40.217144+00:00
-- url     : https://prove2.me/theorems/06383623-eed9-58f2-93c1-5568d0dfdbf6
-- title:
--   Short non-backtracking walks are paths
-- statement:
--   Let $G$ be a simple graph whose girth (length of a shortest cycle, $\infty$ for a forest) is at least $g$. Call a walk $w = (w_0, w_1, \dots, w_\ell)$ *non-backtracking* if it never immediately retraces an edge, that is,
--
--   $$w_{i+2} \ne w_i \qquad \text{for all } 0 \le i \le \ell - 2.$$
--
--   If $w$ is non-backtracking and its length satisfies $\ell < g$, then $w$ is a path: its vertices $w_0, \dots, w_\ell$ are pairwise distinct.
--
--   This is the basic way the girth hypothesis is used in Section 4.2: walks obtained by projecting flow components in the auxiliary network are non-backtracking, and short ones cannot close up.
--
--   **Formalization Note** The walk is a Mathlib `SimpleGraph.Walk`, the $i$-th vertex is `getVert i`, and the girth bound is $(g:\mathbb N_\infty) \le$ `egirth`.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §4.2 'Using the girth', proof of Proposition 4.6, p. 15: 'Every nonempty closed nonbacktracking walk in G has length at least g, since such a walk contains a simple cycle.'

import Mathlib

namespace GirthBethe.Sharp

/-- A non-backtracking walk (no step immediately retraces the previous edge, i.e. the vertex two
steps ahead is never the current vertex) whose length is smaller than the girth is a path. -/
theorem nonbacktracking_walk_isPath_of_lt_girth {V : Type*} {G : SimpleGraph V} (g : ℕ)
    (hg : (g : ℕ∞) ≤ G.egirth) {u v : V} (w : G.Walk u v)
    (hnb : ∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i)
    (hlen : w.length < g) : w.IsPath := by sorry

end GirthBethe.Sharp
