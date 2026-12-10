-- Prove2me | Theorems.hex_36.hex_d7.Thm_StrassenSpectrumObstruction_c7_chebyshev_12digit_rational_bracket
-- name    : StrassenSpectrumObstruction.c7_chebyshev_12digit_rational_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:40:47.886417+00:00
-- url     : https://prove2.me/theorems/36d770c3-3176-5c5b-969f-3ba8d12eb62e
-- title:
--   C7 chebyshev 12digit rational bracket: Theorem 5.1b (12-digit exact rational root-free bracket on `p(t) = 8t^3 - 4t^2 - 4t + 1`)
-- statement:
--   Theorem 5.1b (12-digit exact rational root-free bracket on `p(t) = 8t^3 - 4t^2 - 4t + 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.c7_chebyshev_12digit_rational_bracket` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L602-L656

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.c7_chebyshev_12digit_rational_bracket :
    cheb7Num 900968867902 1000000000000 < 0 ∧
    0 < cheb7Num 900968867903 1000000000000 ∧
    (∀ a b : Int, 0 < b → 9 * b ≤ 10 * a → 0 < 24 * a ^ 2 - 8 * a * b - 4 * b ^ 2) ∧
    (∀ a1 b1 a2 b2 : Int, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a1 * b2 < a2 * b1 → (7 * a1) * (b2 + a2) < (7 * a2) * (b1 + a1)) := by sorry
