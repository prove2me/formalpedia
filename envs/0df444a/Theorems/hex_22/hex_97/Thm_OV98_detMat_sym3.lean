-- Prove2me | Theorems.hex_22.hex_97.Thm_OV98_detMat_sym3
-- name    : OV98.detMat_sym3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:50:05.227102+00:00
-- url     : https://prove2.me/theorems/229797b0-de26-51b1-897a-c0b613b11707
-- title:
--   Det Mat sym3 (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.detMat_sym3` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1157-L1178

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.detMat_sym3 (d1 d2 d3 x y z : Int) :
    detMat 3 (sym3 d1 d2 d3 x y z) =
    d1 * d2 * d3 - d1 * (z * z) - d2 * (y * y) - d3 * (x * x) + 2 * (x * y * z) := by sorry
