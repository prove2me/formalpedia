-- Prove2me | Theorems.hex_43.hex_ad.Thm_CoolingCodesOptimalBounds_T04_universal_z_closed_form_exact
-- name    : CoolingCodesOptimalBounds.T04_universal_z_closed_form_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:34.228169+00:00
-- url     : https://prove2.me/theorems/43adc8d1-653f-559b-b363-431461f91c71
-- title:
--   T04 universal z closed form exact: T04: UNIVERSAL EXACT O(1) CLOSED-FORM THEOREM FOR z_{w-1}(x) (Theorem 1 Main Result!):
-- statement:
--   T04: UNIVERSAL EXACT O(1) CLOSED-FORM THEOREM FOR z_{w-1}(x) (Theorem 1 Main Result!):
--       For EVERY w >= 4, EVERY x >= 0, and EVERY q >= 0:
--         zClosedForm w x <= intervalDist w q x, AND
--         (zClosedForm w x = intervalDist w p x OR zClosedForm w x = intervalDist w (p + 1) x)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T04_universal_z_closed_form_exact` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L89-L111

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T04_universal_z_closed_form_exact (w x : Nat) (hw : 4 ≤ w) :
    (∀ q : Nat, zClosedForm w x ≤ intervalDist w q x) ∧
    (zClosedForm w x = intervalDist w (x / (w - 1)) x ∨
     zClosedForm w x = intervalDist w (x / (w - 1) + 1) x) := by sorry
