-- Prove2me | Theorems.hex_26.hex_76.Thm_CoolingCodesOptimalBounds_T09_family_B_edge_budget_identity
-- name    : CoolingCodesOptimalBounds.T09_family_B_edge_budget_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:16.921659+00:00
-- url     : https://prove2.me/theorems/2676bbed-080b-5bf5-8509-c38d695ab9cb
-- title:
--   T09 family B edge budget identity: T09: BRAND-NEW FAMILY B Exact Edge-Budget Identity for (n, 2w - 1, 1)-RBIBDs (Theorem 2 Part 2!):
-- statement:
--   T09: BRAND-NEW FAMILY B Exact Edge-Budget Identity for (n, 2w - 1, 1)-RBIBDs (Theorem 2 Part 2!):
--       ell * (2w - 1) * (2w - 2) = 2 * ((2w - 3) * (ell * w) + ell)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T09_family_B_edge_budget_identity` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L229-L250

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T09_family_B_edge_budget_identity (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 1) * (2 * w - 2)) = 2 * ((2 * w - 3) * (ell * w) + ell) := by sorry
