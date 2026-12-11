-- Prove2me | Theorems.hex_08.hex_e8.Thm_MitoCristaeConfinementCert_abs_bound_of_sq_le
-- name    : MitoCristaeConfinementCert.abs_bound_of_sq_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:34:41.128155+00:00
-- url     : https://prove2.me/theorems/08e8c4c5-0e65-5250-a496-da213c66f56e
-- title:
--   Abs bound of sq le (ARR-2026-75841S47Z59VMSN2)
-- statement:
--   Formalized theorem `MitoCristaeConfinementCert.abs_bound_of_sq_le` from **Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and Water-Loss Q-Factor Ceilings** (`ARR-2026-75841S47Z59VMSN2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MitoCristaeConfinementCert.lean` (`ARR-2026-75841S47Z59VMSN2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and W", AIRR.SCIENCE record ARR-2026-75841S47Z59VMSN2, https://airr.science/papers/ARR-2026-75841S47Z59VMSN2/ (DOI: 10.5281/zenodo.24650570) — src/lean/MitoCristaeConfinementCert.lean#L339-L354

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem MitoCristaeConfinementCert.abs_bound_of_sq_le (a b : Int) (hb : 0 <= b) (hsq : a * a <= b * b) :
    -b <= a /\ a <= b := by sorry
