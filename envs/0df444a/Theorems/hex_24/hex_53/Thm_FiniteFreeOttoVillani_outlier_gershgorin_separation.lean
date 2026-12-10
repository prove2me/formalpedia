-- Prove2me | Theorems.hex_24.hex_53.Thm_FiniteFreeOttoVillani_outlier_gershgorin_separation
-- name    : FiniteFreeOttoVillani.outlier_gershgorin_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:35.246554+00:00
-- url     : https://prove2.me/theorems/245316ed-deb5-5b52-8024-7944bfd344ab
-- title:
--   Outlier gershgorin separation: (22) Universal Gershgorin separation certificate for the 1-outlier witness at s = 3/4:
-- statement:
--   (22) Universal Gershgorin separation certificate for the 1-outlier witness at s = 3/4:
--       7*d^2 - 36*d + 72 > 0 for ALL integers d, via 7*(7*d^2 - 36*d + 72) = (7*d - 18)^2 + 180 > 0,
--       proving d*a > 2*s*sqrt(d - 2) (zero root collision) for all d >= 4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.outlier_gershgorin_separation` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L331-L345

theorem FiniteFreeOttoVillani.outlier_gershgorin_separation (d : Int) :
    0 < 7 * (d * d) - 36 * d + 72 := by sorry
