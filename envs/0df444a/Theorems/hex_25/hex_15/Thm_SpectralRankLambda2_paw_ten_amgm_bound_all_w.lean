-- Prove2me | Theorems.hex_25.hex_15.Thm_SpectralRankLambda2_paw_ten_amgm_bound_all_w
-- name    : SpectralRankLambda2.paw_ten_amgm_bound_all_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:12:28.317984+00:00
-- url     : https://prove2.me/theorems/2515e6b4-478a-5ed8-a7be-187cdc0fd09a
-- title:
--   Paw ten amgm bound all w: Pure-integer algebraic identity `4 * P³ - (6*L*P - 8*L³)² = 4*(P - L²)*(P - 4*L²)² ≥ 0`
-- statement:
--   Pure-integer algebraic identity `4 * P³ - (6*L*P - 8*L³)² = 4*(P - L²)*(P - 4*L²)² ≥ 0`
--       for all `P ≥ L²`, proving `(y1 + y2)*y1*y2 + 8*L³ ≥ 6*L*y1*y2` without square roots,
--       and hence `10 * L ≤ x + z + y1 + y2` for EVERY positive blowup of the Paw graph (`K₃ + e`)
--       with unique equality at `Paw[5a, a, 2a, 2a]` (`n = 10a`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.paw_ten_amgm_bound_all_w` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L269-L463

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.paw_ten_amgm_bound_all_w
    (x z y1 y2 L : Nat)
    (hz : 1 ≤ z)
    (hD : L * L < y1 * y2)
    (hEq : x * (z * (y1 * y2 - L * L)) =
      L * L * (y1 * y2 - L * L) + z * (L * L * (y1 + y2) + 2 * L * (y1 * y2))) :
    10 * L ≤ x + z + y1 + y2 := by sorry
