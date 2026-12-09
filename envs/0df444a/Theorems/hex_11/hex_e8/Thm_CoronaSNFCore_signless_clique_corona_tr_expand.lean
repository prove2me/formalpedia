-- Prove2me | Theorems.hex_11.hex_e8.Thm_CoronaSNFCore_signless_clique_corona_tr_expand
-- name    : CoronaSNFCore.signless_clique_corona_tr_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:03:29.562023+00:00
-- url     : https://prove2.me/theorems/11e8e548-a110-50f4-a1ca-a6b83007a17a
-- title:
--   Signless clique corona tr expand: Signless-Laplacian clique-corona top-right expansion:
-- statement:
--   Signless-Laplacian clique-corona top-right expansion:
--       (2 * k - 1) * (q + k) - k = (2 * k - 1) * q + 2 * k * (k - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.signless_clique_corona_tr_expand` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L130-L135

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.signless_clique_corona_tr_expand (q k : Int) :
    (2 * k - 1) * (q + k) - k = (2 * k - 1) * q + 2 * k * (k - 1) := by sorry
