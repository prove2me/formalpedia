-- Prove2me | Theorems.hex_1d.hex_c5.Thm_FiniteFreeOttoVillani_hermite_hessian_lower_bound_3
-- name    : FiniteFreeOttoVillani.hermite_hessian_lower_bound_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:11.99112+00:00
-- url     : https://prove2.me/theorems/1dc53aef-40cf-5f85-9e5a-ef061cbf770c
-- title:
--   Hermite hessian lower bound 3: (9) Hermite / Calogero-Moser positive-semidefiniteness (d = 3):
-- statement:
--   (9) Hermite / Calogero-Moser positive-semidefiniteness (d = 3):
--       v^T (gamma I + L_CM) v >= gamma ||v||^2 for all nonnegative weights w12, w13, w23 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.hermite_hessian_lower_bound_3` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L128-L140

theorem FiniteFreeOttoVillani.hermite_hessian_lower_bound_3 (gamma v1 v2 v3 w12 w13 w23 : Int)
    (h12 : 0 ≤ w12) (h13 : 0 ≤ w13) (h23 : 0 ≤ w23) :
    gamma * (v1 * v1 + v2 * v2 + v3 * v3)
      ≤ gamma * (v1 * v1 + v2 * v2 + v3 * v3)
        + w12 * ((v1 - v2) * (v1 - v2))
        + w13 * ((v1 - v3) * (v1 - v3))
        + w23 * ((v2 - v3) * (v2 - v3)) := by sorry
