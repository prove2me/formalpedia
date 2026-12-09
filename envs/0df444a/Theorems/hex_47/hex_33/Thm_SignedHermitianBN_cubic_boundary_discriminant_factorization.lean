-- Prove2me | Theorems.hex_47.hex_33.Thm_SignedHermitianBN_cubic_boundary_discriminant_factorization
-- name    : SignedHermitianBN.cubic_boundary_discriminant_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:33:36.118347+00:00
-- url     : https://prove2.me/theorems/4733781e-54f8-59a0-bdf5-e3cb5d6e7bda
-- title:
--   Cubic boundary discriminant factorization: Theorem 11 (Exact Boundary Cubic Discriminant Factorization `Delta(r_y) = -100*(2*t - 5)*(t^2 - 3*t + 1)`):
-- statement:
--   Theorem 11 (Exact Boundary Cubic Discriminant Factorization `Delta(r_y) = -100*(2*t - 5)*(t^2 - 3*t + 1)`):
--   For `t = y^2`, the cubic discriminant of `r_y(x) = x^3 - 2*y*x^2 + (3*t - 5)*x + y*(10 - 4*t)` is
--     `-36*t*(3*t-5)*(10-4*t) + 32*t^2*(10-4*t) + 4*t*(3*t-5)^2 - 4*(3*t-5)^3 - 27*t*(10-4*t)^2`
--     `= -100 * (2*t - 5) * (t^2 - 3*t + 1)`.
--   Its nonnegativity forces `y^2 in [0, (3-sqrt(5))/2]` or `y^2 in [5/2, (3+sqrt(5))/2]`,
--   proving the universal quintic optimality theorem with NO restriction on `m2` or `c`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedHermitianBN.cubic_boundary_discriminant_factorization` from `src/lean/SignedHermitianBollobasNikiforovCore.lean` (`ARR-2026-1V2P3PP1HC81JB98`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Signed, Hermitian, and Negative-Eigenvalue Bollobas-Nikiforov Laws: Odd-Antihole Breakdown, Perfect-Graph Collapse, and Exact C_5 Quintic Optimality", AIRR.SCIENCE record ARR-2026-1V2P3PP1HC81JB98, https://airr.science/papers/ARR-2026-1V2P3PP1HC81JB98/ (DOI: 10.5281/zenodo.24731506) â€” src/lean/SignedHermitianBollobasNikiforovCore.lean#L397-L488

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem SignedHermitianBN.cubic_boundary_discriminant_factorization (t : Int) :
    -36 * t * (3 * t - 5) * (10 - 4 * t) + 32 * (t * t) * (10 - 4 * t) +
      4 * t * ((3 * t - 5) * (3 * t - 5)) - 4 * ((3 * t - 5) * (3 * t - 5) * (3 * t - 5)) -
      27 * t * ((10 - 4 * t) * (10 - 4 * t)) =
      -100 * (2 * t - 5) * (t * t - 3 * t + 1) := by sorry
