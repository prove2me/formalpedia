-- Prove2me | Theorems.hex_46.hex_58.Thm_MitoCristaeConfinementCert_lamellar_elliptic_and_type2_boundaries
-- name    : MitoCristaeConfinementCert.lamellar_elliptic_and_type2_boundaries
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:34:10.24561+00:00
-- url     : https://prove2.me/theorems/4658956a-6f42-523d-86a6-b4996b0b50eb
-- title:
--   Lamellar elliptic and type2 boundaries
-- statement:
--   Theorem 7: Exact Elliptic Re-Entry & Type-II Hyperbolic Phase Boundaries (for 0 < p < q, eW > 0, eL < 0): (a) If q*eL + p*eW < 0 and p*eL + q*eW > 0, then eps_par > 0 AND eps_perp > 0 (elliptic re-entry!). (b) If p*eL + q*eW < 0, then automatically q*eL + p*eW < 0, giving eps_par < 0 AND eps_perp > 0 (Type-II Hyperbolic!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoCristaeConfinementCert.lamellar_elliptic_and_type2_boundaries` from `src/lean/MitoCristaeConfinementCert.lean` (`ARR-2026-75841S47Z59VMSN2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and W", AIRR.SCIENCE record ARR-2026-75841S47Z59VMSN2, https://airr.science/papers/ARR-2026-75841S47Z59VMSN2/ (DOI: 10.5281/zenodo.24650570) — src/lean/MitoCristaeConfinementCert.lean#L156-L168

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem MitoCristaeConfinementCert.lamellar_elliptic_and_type2_boundaries (p q eL eW : Int)
    (_hp : 0 < p) (hpltq : p < q) (heW : 0 < eW) (heL : eL < 0)
    (hParNeg : p * eL + q * eW < 0) :
    q * eL + p * eW < 0 /\ eL * eW < 0 := by sorry
