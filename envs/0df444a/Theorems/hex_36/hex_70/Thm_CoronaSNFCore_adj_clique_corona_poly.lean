-- Prove2me | Theorems.hex_36.hex_70.Thm_CoronaSNFCore_adj_clique_corona_poly
-- name    : CoronaSNFCore.adj_clique_corona_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:02:58.800119+00:00
-- url     : https://prove2.me/theorems/36705e5a-03e6-5967-8bff-c11dee569d21
-- title:
--   Adj clique corona poly: Adjacency clique-corona specialization (alpha = -1, beta = 1):
-- statement:
--   Adjacency clique-corona specialization (alpha = -1, beta = 1):
--       k - ((-1) + k * 1) * m = k - (k - 1) * m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.adj_clique_corona_poly` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L108-L114

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.adj_clique_corona_poly (m k : Int) :
    k - ((-1) + k * 1) * m = k - (k - 1) * m := by sorry
