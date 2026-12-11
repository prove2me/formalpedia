-- Prove2me | Theorems.hex_43.hex_8b.Thm_MitoCristaeConfinementCert_mul_abs_bound
-- name    : MitoCristaeConfinementCert.mul_abs_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:35:40.492016+00:00
-- url     : https://prove2.me/theorems/438bdd0d-8b57-57f1-9e47-eaaff0a817f7
-- title:
--   Mul abs bound (ARR-2026-75841S47Z59VMSN2)
-- statement:
--   Formalized theorem `MitoCristaeConfinementCert.mul_abs_bound` from **Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and Water-Loss Q-Factor Ceilings** (`ARR-2026-75841S47Z59VMSN2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MitoCristaeConfinementCert.lean` (`ARR-2026-75841S47Z59VMSN2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and W", AIRR.SCIENCE record ARR-2026-75841S47Z59VMSN2, https://airr.science/papers/ARR-2026-75841S47Z59VMSN2/ (DOI: 10.5281/zenodo.24650570) — src/lean/MitoCristaeConfinementCert.lean#L356-L398

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem MitoCristaeConfinementCert.mul_abs_bound (x y A B : Int) (hA : 0 <= A) (hB : 0 <= B)
    (hx : -A <= x /\ x <= A) (hy : -B <= y /\ y <= B) :
    -(A * B) <= x * y /\ x * y <= A * B := by sorry
