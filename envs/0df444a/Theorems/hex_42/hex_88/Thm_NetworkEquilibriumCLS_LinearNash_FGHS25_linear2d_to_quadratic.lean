-- Prove2me | Theorems.hex_42.hex_88.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_linear2d_to_quadratic
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.linear2d_to_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:44.538529+00:00
-- url     : https://prove2.me/theorems/4288a82f-e314-46be-a263-1b9fa9a4ef45
-- title:
--   2D-linear-KKT reduces to quadratic-KKT
-- statement:
--   **Proposition 3.1** (FGHS25). There is a polynomial-time search reduction from 2D-linear-KKT to quadratic-KKT.
--
--   Given $\varepsilon,\delta>0$ and a two-input truncated linear circuit $C$, one constructs in polynomial time a degree-2 polynomial $p$ on the box $[0,1]^{3n-4}$ such that from every exact KKT point $(y,z)$ of $\min p$ over the box, the pair $(y_1,y_2)$ is a solution of the 2D-linear-KKT instance, i.e. it satisfies the $\varepsilon$-KKT conditions for some element of $\tilde\partial_\delta C(y_1,y_2)$.
--
--   This is the first of the two steps proving that computing KKT points of quadratic programs is CLS-complete.
--
--   **Formalization Note** Quadratic-KKT is the platform's `quadraticSearch` (exact box KKT points of $\tfrac12 z^\top Qz+c^\top z$ with symmetric rational $Q$); reductions are Levin search reductions with Cook-machine polynomial-time instance and answer maps.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 3, Proposition 3.1 (p. 14) and its proof (pp. 15-16)

import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem linear2d_to_quadratic : SearchReduces linear2dSearch quadraticSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
