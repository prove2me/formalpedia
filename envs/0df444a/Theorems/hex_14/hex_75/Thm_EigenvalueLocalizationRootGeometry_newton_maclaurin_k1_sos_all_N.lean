-- Prove2me | Theorems.hex_14.hex_75.Thm_EigenvalueLocalizationRootGeometry_newton_maclaurin_k1_sos_all_N
-- name    : EigenvalueLocalizationRootGeometry.newton_maclaurin_k1_sos_all_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:03:16.677177+00:00
-- url     : https://prove2.me/theorems/1475910d-7dcd-5e3a-a942-f4a1a0cea83b
-- title:
--   Newton maclaurin k1 sos all N: **Theorem 23** (`newton_maclaurin_k1_sos_all_N`):
-- statement:
--   **Theorem 23** (`newton_maclaurin_k1_sos_all_N`):
--       Exact all-`N` (`N ≥ 1`) Newton-Maclaurin `k = 1` log-concavity SOS identity for ALL real
--       (positive, zero, or negative) roots `r : Nat → Int`:
--       `(N - 1) * (∑ r_i)^2 - 2 * N * (∑_{i<j} r_i r_j) = ∑_{i<j} (r_i - r_j)^2 ≥ 0`,
--       proving `E_1(r)^2 ≥ E_2(r)` for every `N ≥ 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.newton_maclaurin_k1_sos_all_N` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1445-L1472

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.newton_maclaurin_k1_sos_all_N (r : Nat → Int) :
    ∀ N : Nat,
      ((N : Int) - 1) * (sum1 r N) ^ 2 - 2 * (N : Int) * sumPairs (fun i j => r i * r j) N
        = sumPairs (fun i j => (r i - r j) ^ 2) N ∧
      2 * (N : Int) * sumPairs (fun i j => r i * r j) N ≤ ((N : Int) - 1) * (sum1 r N) ^ 2 := by sorry
