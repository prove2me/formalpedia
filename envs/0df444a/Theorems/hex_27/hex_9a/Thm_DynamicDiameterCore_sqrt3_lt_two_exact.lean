-- Prove2me | Theorems.hex_27.hex_9a.Thm_DynamicDiameterCore_sqrt3_lt_two_exact
-- name    : DynamicDiameterCore.sqrt3_lt_two_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:37:44.782742+00:00
-- url     : https://prove2.me/theorems/279acc29-d851-5f3a-9319-bfa66cd69f16
-- title:
--   Sqrt3 lt two exact: Theorem 4 (Universal Exact Squared-Approximation Threshold sqrt(3) < 2):
-- statement:
--   Theorem 4 (Universal Exact Squared-Approximation Threshold sqrt(3) < 2):
--       For every positive integer scale D >= 1, 3 * D^2 < (2 * D)^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DynamicDiameterCore.sqrt3_lt_two_exact` from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L135-L144

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.sqrt3_lt_two_exact (D : Int) (hD : 1 ≤ D) :
    3 * (D * D) < (2 * D) * (2 * D) := by sorry
