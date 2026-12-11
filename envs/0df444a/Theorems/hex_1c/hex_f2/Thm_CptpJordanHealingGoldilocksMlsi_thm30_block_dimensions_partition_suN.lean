-- Prove2me | Theorems.hex_1c.hex_f2.Thm_CptpJordanHealingGoldilocksMlsi_thm30_block_dimensions_partition_suN
-- name    : CptpJordanHealingGoldilocksMlsi.thm30_block_dimensions_partition_suN
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:40.871386+00:00
-- url     : https://prove2.me/theorems/1cf2921d-a365-5faa-9599-2d452e27f835
-- title:
--   Thm30 block dimensions partition su N: Theorem 30: Exact Dimensional Partition of su(N) into (V_rad, V_cross, V_perp0):
-- statement:
--   Theorem 30: Exact Dimensional Partition of su(N) into (V_rad, V_cross, V_perp0):
--       1 + 2*(N - 1) + (N^2 - 2N) = N^2 - 1 for every N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm30_block_dimensions_partition_suN` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L351-L355

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm30_block_dimensions_partition_suN (N : Int) :
    1 + 2 * (N - 1) + (N * N - 2 * N) = N * N - 1 := by sorry
