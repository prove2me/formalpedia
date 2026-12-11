-- Prove2me | Theorems.hex_45.hex_e8.Thm_SphericalTomaszewskiAll24_thm1_newton_e4_bound
-- name    : SphericalTomaszewskiAll24.thm1_newton_e4_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:54.729321+00:00
-- url     : https://prove2.me/theorems/45e8f6f8-729f-5295-a1cf-6de3ab1ea109
-- title:
--   Thm1 newton e4 bound (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm1_newton_e4_bound` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L99-L122

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm1_newton_e4_bound : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) →
    4 * elemSym4 xs ≤ xs.sum * elemSym3 xs := by sorry
