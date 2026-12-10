-- Prove2me | Theorems.hex_07.hex_91.Thm_FiniteFreeOttoVillani_outlier_denominator_lower_bound
-- name    : FiniteFreeOttoVillani.outlier_denominator_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:41.155545+00:00
-- url     : https://prove2.me/theorems/0791e83f-d2b0-546e-8177-2a8b7f0ed1c5
-- title:
--   Outlier denominator lower bound: (23) Exact denominator lower bound for Gershgorin sum u_j at s = 3/4 for ALL d >= 12:
-- statement:
--   (23) Exact denominator lower bound for Gershgorin sum u_j at s = 3/4 for ALL d >= 12:
--       48 * ((d*a)^2 - (9/4)*(d-2) - d^2/3) = 5*d^2 - 54*d + 216 > 0 for all d >= 12!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.outlier_denominator_lower_bound` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L347-L356

theorem FiniteFreeOttoVillani.outlier_denominator_lower_bound (d : Int) (hd : 12 ≤ d) :
    0 < 5 * (d * d) - 54 * d + 216 := by sorry
