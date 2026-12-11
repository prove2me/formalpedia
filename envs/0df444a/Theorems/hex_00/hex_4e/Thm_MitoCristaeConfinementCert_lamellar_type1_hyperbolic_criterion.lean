-- Prove2me | Theorems.hex_00.hex_4e.Thm_MitoCristaeConfinementCert_lamellar_type1_hyperbolic_criterion
-- name    : MitoCristaeConfinementCert.lamellar_type1_hyperbolic_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:34:01.427075+00:00
-- url     : https://prove2.me/theorems/004e65d4-63e6-5bfc-8269-2482e6351df6
-- title:
--   Lamellar type1 hyperbolic criterion
-- statement:
--   Theorem 6: Exact Type-I Hyperbolic Phase Criterion for Lamellar Cristae (phi < 1/2, i.e., p < q): When eW > 0, eL < 0, and 0 < p < q: If q*eL + p*eW > 0 (i.e., -p/q * eW < eL < 0), then BOTH p*eL + q*eW > 0 (eps_par > 0) AND eL*eW < 0 with denominator q*eL + p*eW > 0 (so eps_perp < 0 => Type-I Hyperbolic!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoCristaeConfinementCert.lamellar_type1_hyperbolic_criterion` from `src/lean/MitoCristaeConfinementCert.lean` (`ARR-2026-75841S47Z59VMSN2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and W", AIRR.SCIENCE record ARR-2026-75841S47Z59VMSN2, https://airr.science/papers/ARR-2026-75841S47Z59VMSN2/ (DOI: 10.5281/zenodo.24650570) — src/lean/MitoCristaeConfinementCert.lean#L139-L151

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem MitoCristaeConfinementCert.lamellar_type1_hyperbolic_criterion (p q eL eW : Int)
    (_hp : 0 < p) (hpltq : p < q) (heW : 0 < eW) (heL : eL < 0)
    (hDen : 0 < q * eL + p * eW) :
    0 < p * eL + q * eW /\ eL * eW < 0 := by sorry
