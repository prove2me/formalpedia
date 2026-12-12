-- Prove2me | Theorems.hex_34.hex_69.Thm_CoolingCodesOptimalBounds_T13_t2_strict_edge_jump
-- name    : CoolingCodesOptimalBounds.T13_t2_strict_edge_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:46.620517+00:00
-- url     : https://prove2.me/theorems/346936e8-08ad-5e0e-974e-f0a0dafdcf23
-- title:
--   T13 t2 strict edge jump: T13: Strict Edge Jump at t = 2 (r = 1): 3 * C(w, 2) > w^2 for ALL w >= 4!
-- statement:
--   T13: Strict Edge Jump at t = 2 (r = 1): 3 * C(w, 2) > w^2 for ALL w >= 4!
--       In doubled integers: 3 * w * (w - 1) > 2 * w * w for every w >= 4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T13_t2_strict_edge_jump` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L297-L305

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T13_t2_strict_edge_jump (w : Nat) (hw : 4 ≤ w) :
    2 * (w * w) < 3 * (w * (w - 1)) := by sorry
