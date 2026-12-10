-- Prove2me | Theorems.hex_14.hex_b4.Thm_FiniteFreeOttoVillani_jacobi_wall_core
-- name    : FiniteFreeOttoVillani.jacobi_wall_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:23.523904+00:00
-- url     : https://prove2.me/theorems/14b4737a-7b7f-560f-8fd0-49545aa3297a
-- title:
--   Jacobi wall core: (13) Sharp Jacobi wall curvature identity (Titu / Cauchy-Schwarz without division):
-- statement:
--   (13) Sharp Jacobi wall curvature identity (Titu / Cauchy-Schwarz without division):
--       (p^2 c^2 + q^2 s^2)(s^2 + c^2) - (p + q)^2 s^2 c^2 = (p c^2 - q s^2)^2 >= 0,
--       certifying (a+1)/(4 sin^2(th/2)) + (b+1)/(4 cos^2(th/2)) >= (sqrt(a+1) + sqrt(b+1))^2 / 4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_wall_core` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L190-L212

theorem FiniteFreeOttoVillani.jacobi_wall_core (p q S C : Int) :
    (p * p * C + q * q * S) * (S + C) - ((p + q) * (p + q)) * (S * C)
      = (p * C - q * S) * (p * C - q * S) := by sorry
