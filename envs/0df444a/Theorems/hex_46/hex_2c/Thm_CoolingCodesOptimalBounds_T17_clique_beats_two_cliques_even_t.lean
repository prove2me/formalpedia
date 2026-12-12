-- Prove2me | Theorems.hex_46.hex_2c.Thm_CoolingCodesOptimalBounds_T17_clique_beats_two_cliques_even_t
-- name    : CoolingCodesOptimalBounds.T17_clique_beats_two_cliques_even_t
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:10.974136+00:00
-- url     : https://prove2.me/theorems/462cabec-3598-5bd1-94d4-e5dc94b75829
-- title:
--   T17 clique beats two cliques even t: T17: Exact Inequality (w + t) * (w + t - 1) < 2 * B(w, t) for Even t = 2r < w - 3 (Liu et al. Eq. 17):
-- statement:
--   T17: Exact Inequality (w + t) * (w + t - 1) < 2 * B(w, t) for Even t = 2r < w - 3 (Liu et al. Eq. 17):
--       Proves (w + 2r)*(w + 2r - 1) < 2 * (w + r - 1)^2 for ALL w >= 2r + 4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T17_clique_beats_two_cliques_even_t` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L341-L366

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T17_clique_beats_two_cliques_even_t (w r : Nat) (hr : 1 ≤ r) (hw : 2 * r + 4 ≤ w) :
    (w + 2 * r) * (w + 2 * r - 1) < 2 * ((w + r - 1) * (w + r - 1)) := by sorry
