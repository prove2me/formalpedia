-- Prove2me | Theorems.hex_00.hex_c9.Thm_SignedHermitianBN_c5_extremal_quintic_factorization
-- name    : SignedHermitianBN.c5_extremal_quintic_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:32:33.576564+00:00
-- url     : https://prove2.me/theorems/00c98bec-5f8b-5fe5-b14a-1c4cad311c82
-- title:
--   C5 extremal quintic factorization: Theorem 1 (Exact C_5 Golden-Ratio Quintic Double-Root Factorization):
-- statement:
--   Theorem 1 (Exact C_5 Golden-Ratio Quintic Double-Root Factorization):
--   At `m2 = 5, c = 2`, the normalized C_5 characteristic polynomial factors identically as
--     `(x + 2) * (x^2 - x - 1)^2 = x^5 - 5*x^3 + 5*x + 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedHermitianBN.c5_extremal_quintic_factorization` from `src/lean/SignedHermitianBollobasNikiforovCore.lean` (`ARR-2026-1V2P3PP1HC81JB98`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Signed, Hermitian, and Negative-Eigenvalue Bollobas-Nikiforov Laws: Odd-Antihole Breakdown, Perfect-Graph Collapse, and Exact C_5 Quintic Optimality", AIRR.SCIENCE record ARR-2026-1V2P3PP1HC81JB98, https://airr.science/papers/ARR-2026-1V2P3PP1HC81JB98/ (DOI: 10.5281/zenodo.24731506) â€” src/lean/SignedHermitianBollobasNikiforovCore.lean#L38-L68

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem SignedHermitianBN.c5_extremal_quintic_factorization (x : Int) :
    (x + 2) * ((x * x - x - 1) * (x * x - x - 1)) =
      x * x * x * x * x - 5 * (x * x * x) + 5 * x + 2 := by sorry
