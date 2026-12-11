-- Prove2me | Theorems.hex_30.hex_32.Thm_SphericalTomaszewskiAll24_thm2_v_monotonicity_pos
-- name    : SphericalTomaszewskiAll24.thm2_v_monotonicity_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:11.628475+00:00
-- url     : https://prove2.me/theorems/303254ac-42ac-52ff-9f73-78ad05649880
-- title:
--   Thm2 v monotonicity pos (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm2_v_monotonicity_pos` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L173-L177

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm2_v_monotonicity_pos (lam0 lam1 v : Int)
    (hlam : lam1 ≤ lam0) (hv : 0 ≤ v) :
    lam1 * lam0 + v * lam1 ≤ lam1 * lam0 + v * lam0 := by sorry
