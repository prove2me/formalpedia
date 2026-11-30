-- Prove2me | Theorems.hex_0c.hex_82.Thm_NetworkEquilibriumCLS_LinearNash_nodemaxcut_to_maxcut
-- name    : NetworkEquilibriumCLS.LinearNash.nodemaxcut_to_maxcut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:39:18.374982+00:00
-- url     : https://prove2.me/theorems/0c82d015-f665-5152-88b5-9a95e5a84272
-- title:
--   Local-Node-Max-Cut reduces to Local-Max-Cut
-- statement:
--   Local-Node-Max-Cut reduces to weighted Local-Max-Cut by a polynomial-time search reduction.
--
--   Given a vertex-weighted graph with weights $w_v>0$, the reduction outputs the edge-weighted graph on the same vertices with edge weights
--   $$w_{uv}=w_u\,w_v\quad\text{for every edge }\{u,v\},$$
--   and weight $0$ for non-edges. A cut is locally optimal for one instance exactly when it is locally optimal for the other, so the decoder returns the answer unchanged.
--
--   This is the observation of FKLMPS that Node-Max-Cut is a special case of Max-Cut. It transfers their PLS-hardness of Local-Node-Max-Cut (Theorem 4) to Local-Max-Cut.
--
--   **Formalization Note** Search reductions are the platform's `SearchReduces`, with polynomial time on Cook's one-tape machines.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, §2 'Max-Cut and Node-Max-Cut' (PDF p.5): Node-Max-Cut is the special case w_e = w_u w_v of Max-Cut

import Mathlib
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem nodemaxcut_to_maxcut : SearchReduces nodeMaxCutSearch maxcutSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
