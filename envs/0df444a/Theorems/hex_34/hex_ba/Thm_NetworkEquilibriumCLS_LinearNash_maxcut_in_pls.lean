-- Prove2me | Theorems.hex_34.hex_ba.Thm_NetworkEquilibriumCLS_LinearNash_maxcut_in_pls
-- name    : NetworkEquilibriumCLS.LinearNash.maxcut_in_pls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:01:56.351791+00:00
-- url     : https://prove2.me/theorems/34ba5bdc-b4fc-5cd5-9b71-4627e4379c18
-- title:
--   Local Max-Cut (flip neighborhood) is in PLS
-- statement:
--   **Local Max-Cut** takes $n$ vertices with nonnegative integer weights $w_{ij}$ on the pairs $i<j$, and asks for a cut $b\in\{0,1\}^n$ that is locally maximal under the flip neighborhood: for every vertex $q$,
--   $$\mathrm{cut}_w(b^{(q)})\le\mathrm{cut}_w(b),\qquad \mathrm{cut}_w(b)=\sum_{i<j,\ b_i\neq b_j}w_{ij},$$
--   where $b^{(q)}$ is $b$ with coordinate $q$ flipped.
--
--   **Theorem.** Local Max-Cut lies in PLS. That is:
--
--   1. it is a TFNP problem: every instance has an answer (a global maximum cut), answers have polynomial length, and the answer relation is polynomial-time checkable;
--   2. it reduces, by a polynomial-time search reduction, to LocalOpt, the canonical PLS-complete problem given by a potential circuit and a neighbor circuit on $n$-bit strings.
--
--   This is the membership half of the PLS-completeness of Max-Cut/Flip used in Lemma 3.2.
--
--   **Formalization Note** PLS is the class `InPLS` (TFNP and a reduction to `ConstrSOSP.LocalOpt`); search reductions are polynomial time on Cook's one-tape machines.
-- source:
--   Schäffer and Yannakakis, Simple Local Search Problems that are Hard to Solve, SIAM J. Comput. 20(1), 56–87 (1991), https://doi.org/10.1137/0220004, Definition 2.8 (p.61) and Corollary 5.12, Max-Cut clause (p.83), membership half; the PLS framework is Johnson, Papadimitriou and Yannakakis, How easy is local search?, JCSS 37 (1988), §2

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem maxcut_in_pls : InPLS maxcutSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
