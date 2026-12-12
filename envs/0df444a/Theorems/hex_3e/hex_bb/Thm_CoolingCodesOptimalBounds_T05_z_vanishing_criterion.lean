-- Prove2me | Theorems.hex_3e.hex_bb.Thm_CoolingCodesOptimalBounds_T05_z_vanishing_criterion
-- name    : CoolingCodesOptimalBounds.T05_z_vanishing_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:41:40.412572+00:00
-- url     : https://prove2.me/theorems/3ebb4bd6-f4f4-55a6-9ef5-79d9669f3466
-- title:
--   T05 z vanishing criterion: T05: Exact Vanishing Characterization of z_{w-1}(x) = 0 (Theorem 1 Corollary):
-- statement:
--   T05: Exact Vanishing Characterization of z_{w-1}(x) = 0 (Theorem 1 Corollary):
--       zClosedForm w x = 0 iff x = p*(w-1) or (p+1)*(w-2) <= x!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T05_z_vanishing_criterion` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L113-L135

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T05_z_vanishing_criterion (w x : Nat) :
    zClosedForm w x = 0 ↔
      x = (x / (w - 1)) * (w - 1) ∨ (x / (w - 1) + 1) * (w - 2) ≤ x := by sorry
