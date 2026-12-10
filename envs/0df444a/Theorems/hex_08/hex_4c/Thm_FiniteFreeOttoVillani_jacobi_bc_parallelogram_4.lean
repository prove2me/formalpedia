-- Prove2me | Theorems.hex_08.hex_4c.Thm_FiniteFreeOttoVillani_jacobi_bc_parallelogram_4
-- name    : FiniteFreeOttoVillani.jacobi_bc_parallelogram_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:11.652929+00:00
-- url     : https://prove2.me/theorems/084c2d67-b85c-543f-9adc-9643de75163d
-- title:
--   Jacobi bc parallelogram 4: (12) Exact Jacobi BC_d parallelogram identity (d = 4):
-- statement:
--   (12) Exact Jacobi BC_d parallelogram identity (d = 4):
--       sum_{1<=i<j<=4} ((v_j - v_i)^2 + (v_j + v_i)^2) = 2 * (4 - 1) * sum v_i^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_bc_parallelogram_4` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L170-L188

theorem FiniteFreeOttoVillani.jacobi_bc_parallelogram_4 (v1 v2 v3 v4 : Int) :
    ((v2 - v1) * (v2 - v1) + (v2 + v1) * (v2 + v1))
      + ((v3 - v1) * (v3 - v1) + (v3 + v1) * (v3 + v1))
      + ((v4 - v1) * (v4 - v1) + (v4 + v1) * (v4 + v1))
      + ((v3 - v2) * (v3 - v2) + (v3 + v2) * (v3 + v2))
      + ((v4 - v2) * (v4 - v2) + (v4 + v2) * (v4 + v2))
      + ((v4 - v3) * (v4 - v3) + (v4 + v3) * (v4 + v3))
      = 6 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) := by sorry
