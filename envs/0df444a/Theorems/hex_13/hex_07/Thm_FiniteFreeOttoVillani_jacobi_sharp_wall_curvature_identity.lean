-- Prove2me | Theorems.hex_13.hex_07.Thm_FiniteFreeOttoVillani_jacobi_sharp_wall_curvature_identity
-- name    : FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:58.900421+00:00
-- url     : https://prove2.me/theorems/130794db-fc09-51a7-b158-03473ad094e6
-- title:
--   Jacobi sharp wall curvature identity (ARR-2026-58NC385TXN8CDT3H)
-- statement:
--   Formalized theorem `FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_identity` from **Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Chambers** (`ARR-2026-58NC385TXN8CDT3H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L214-L218

theorem FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_identity (p q s c : Int) :
    (p * p * (c * c) + q * q * (s * s)) * (s * s + c * c)
      - ((p + q) * (p + q)) * ((s * s) * (c * c))
      = (p * (c * c) - q * (s * s)) * (p * (c * c) - q * (s * s)) := by sorry
