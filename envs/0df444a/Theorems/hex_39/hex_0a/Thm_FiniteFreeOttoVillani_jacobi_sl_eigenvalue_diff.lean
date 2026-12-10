-- Prove2me | Theorems.hex_39.hex_0a.Thm_FiniteFreeOttoVillani_jacobi_sl_eigenvalue_diff
-- name    : FiniteFreeOttoVillani.jacobi_sl_eigenvalue_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:29.940117+00:00
-- url     : https://prove2.me/theorems/390a2096-57d9-512d-b778-91cd7ecf85f6
-- title:
--   Jacobi sl eigenvalue diff: (17) Exact Jacobi Vieta-Sturm-Liouville eigenvalue difference identity:
-- statement:
--   (17) Exact Jacobi Vieta-Sturm-Liouville eigenvalue difference identity:
--       d(d + a + b + 1) - m(m + a + b + 1) = (d - m)(d + m + a + b + 1),
--       giving Spec(Hess F_Jac*) = {k(2d + a + b + 1 - k)/2 : k = 1..d}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_sl_eigenvalue_diff` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L245-L254

theorem FiniteFreeOttoVillani.jacobi_sl_eigenvalue_diff (d m a b : Int) :
    d * (d + a + b + 1) - m * (m + a + b + 1)
      = (d - m) * (d + m + a + b + 1) := by sorry
