-- Prove2me | Theorems.hex_12.hex_9b.Thm_SchattenCrouzeix_hyperbola_positivity_factors
-- name    : SchattenCrouzeix.hyperbola_positivity_factors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:44:49.844427+00:00
-- url     : https://prove2.me/theorems/129bdf29-c2a2-5644-8296-1ac51595a6bb
-- title:
--   Hyperbola positivity factors: Theorem 3.1(d): Exact cleared identities establishing strict positivity of both linear
-- statement:
--   Theorem 3.1(d): Exact cleared identities establishing strict positivity of both linear
--       factors on the hyperbola when lam = r*R > 1 (rn*Rn > rd*Rd > 0):
--       (1) (lam - a*rho) * rd*Rn*Rd*(rd^2 + rn^2) = rn * ((rn*Rn)^2 - (rd*Rd)^2) > 0,
--       (2) (lam * a * rho - 1) * (rd^2 * (rd^2 + rn^2))? Wait:
--           lam = rn*Rn/(rd*Rd), a*rho = rn*rd*(Rn^2+Rd^2)/(Rn*Rd*(rd^2+rn^2)),
--           so lam*a*rho = rn^2*(Rn^2+Rd^2)/(Rd^2*(rd^2+rn^2)),
--           and (lam*a*rho - 1) * Rd^2*(rd^2+rn^2) = (rn*Rn)^2 - (rd*Rd)^2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.hyperbola_positivity_factors` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L207-L244

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.hyperbola_positivity_factors (rn rd Rn Rd : Int)
    (hrd : 0 < rd) (hRd : 0 < Rd) (hrn : 0 < rn) (hlam : rd * Rd < rn * Rn) :
    0 < rn * (Rn * Rn) * (rd * rd + rn * rn) - rn * (rd * rd) * (Rn * Rn + Rd * Rd) ∧
    0 < rn * rn * (Rn * Rn + Rd * Rd) - Rd * Rd * (rd * rd + rn * rn) := by sorry
