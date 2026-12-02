-- Prove2me | Theorems.hex_20.hex_92.Thm_OAI_Nagata_nagata_conjecture_coordinates
-- name    : OAI.Nagata.nagata_conjecture_coordinates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:26:15.132899+00:00
-- url     : https://prove2.me/theorems/2092cb66-8499-5480-824a-423884fe534f
-- title:
--   Theorem 1.1 — the inequality for nonzero homogeneous forms
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** For every integer $r \ge 10$, there is a countable union $E_r$ of proper Zariski-closed subsets of $U_r$, with nonempty complement, such that the following holds for every tuple $(p_1, \dots, p_r) \notin E_r$. If $C$ is a nonzero effective plane curve of degree $d \ge 1$ and $m_1, \dots, m_r \in \mathbb{Z}_{\ge 0}$ satisfy $\mathrm{mult}_{p_i} C \ge m_i$, then $d\sqrt{r} > \sum_{i=1}^{r} m_i$.”
--
--   The statement is the theorem with the curve given by its equation, `FullNagata` of the bundle `Def_NagataCurves`: for every $r \ge 10$ there is a sequence of Zariski-closed proper subsets $E_0, E_1, \dots$ of $U_r$ with some tuple in none of them, such that for every tuple $p$ in none of them, every $d \ge 1$, every nonzero homogeneous polynomial $F \in \mathbb{C}[x_0,x_1,x_2]$ of degree $d$ and every $m_1, \dots, m_r \in \mathbb{N}$ such that, for each $i$ and each affine chart containing $p_i$, the dehomogenization of $F$ lies in the $m_i$-th power of the maximal ideal of $p_i$: $\sum_i m_i < d\sqrt{r}$. The paper defines effective plane curves and their multiplicity on p. 1: “A nonzero effective plane curve is the zero divisor of a nonzero homogeneous form of degree $d \ge 1$. Its multiplicity at a point is the order of that form in the regular local ring.”
-- source:
--   OpenAI, Nagata's conjecture for plane curves, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf, p. 1, Theorem 1.1 (homogeneous forms); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Nagata.lean (result family 039), Apache License 2.0

import Definitions.hex_4c.hex_9a.Def_NagataCurves

open scoped BigOperators

namespace OAI.Nagata
open ProjectiveGeometry

theorem nagata_conjecture_coordinates : FullNagata := by
  sorry

end OAI.Nagata
