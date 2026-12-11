-- Prove2me | Theorems.hex_0b.hex_9d.Thm_SphericalTomaszewskiAll24_thm4_pythagorean_thresholds
-- name    : SphericalTomaszewskiAll24.thm4_pythagorean_thresholds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:38.113089+00:00
-- url     : https://prove2.me/theorems/0b9d366e-eb0f-5842-8478-ccaba1a23cea
-- title:
--   Thm4 pythagorean thresholds (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm4_pythagorean_thresholds` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L307-L312

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm4_pythagorean_thresholds :
    (160 * 160 + 231 * 231 = 281 * 281) ∧
    (104 * 104 + 153 * 153 = 185 * 185) ∧
    (281 - 160 = 11 * 11 ∧ 281 + 160 = 21 * 21 ∧ 231 = 11 * 21) ∧
    (185 - 104 = 9 * 9 ∧ 185 + 104 = 17 * 17 ∧ 153 = 9 * 17) := by sorry
