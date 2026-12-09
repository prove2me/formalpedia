-- Prove2me | Theorems.hex_2f.hex_c9.Thm_DistanceLaplacianBrouwerCore_midpoint_clique_even_ws_minus_binom
-- name    : DistanceLaplacianBrouwerCore.midpoint_clique_even_ws_minus_binom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:00:19.86092+00:00
-- url     : https://prove2.me/theorems/2fc9dbac-19af-5804-8975-50b112309522
-- title:
--   Midpoint clique even ws minus binom: Exact cleared-denominator identity for even-diameter midpoint-clique G(2M, a) (Theorem 1.4)
-- statement:
--   Exact cleared-denominator identity for even-diameter midpoint-clique G(2M, a) (Theorem 1.4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianBrouwerCore.midpoint_clique_even_ws_minus_binom` from `src/lean/DistanceLaplacianBrouwerCore.lean` (`ARR-2026-5VQH8XHREM9JRBJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean#L291-L359

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem DistanceLaplacianBrouwerCore.midpoint_clique_even_ws_minus_binom (p h : Nat) (hh : 1 ≤ h) :
    2 * (p * p * p - p) + 6 * p * p * (p + 2 * h + 1) + 6 * p =
    (2 * p) * (2 * p + 1) * (2 * p + 2) + 6 * (2 * h - 1) * (p * p) := by sorry
