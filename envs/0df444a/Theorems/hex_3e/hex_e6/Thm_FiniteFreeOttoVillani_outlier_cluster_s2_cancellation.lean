-- Prove2me | Theorems.hex_3e.hex_e6.Thm_FiniteFreeOttoVillani_outlier_cluster_s2_cancellation
-- name    : FiniteFreeOttoVillani.outlier_cluster_s2_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:41.669875+00:00
-- url     : https://prove2.me/theorems/3ee6bd79-0be5-5f1c-abfe-e651792aec02
-- title:
--   Outlier cluster s2 cancellation: (20) Exact s^2 cancellation in the main Fisher information of the 1-outlier + scaled He_{d-1}
-- statement:
--   (20) Exact s^2 cancellation in the main Fisher information of the 1-outlier + scaled He_{d-1}
--       witness x^(d)(s) on S_d: writing s = u / v (rational), multiplying
--       d*(1 - ((d-2)/d)*s^2) + (d-2)*(s - 1/s)^2 = (d-2)/s^2 - d + 4 by u^2 * v^2 gives an exact
--       integer identity where the u^4 term cancels identically for all d!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.outlier_cluster_s2_cancellation` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L277-L309

theorem FiniteFreeOttoVillani.outlier_cluster_s2_cancellation (d u v : Int) :
    (d * (v * v) - (d - 2) * (u * u)) * (u * u)
      + (d - 2) * ((u * u - v * v) * (u * u - v * v))
      = (v * v) * ((d - 2) * (v * v) + (4 - d) * (u * u)) := by sorry
