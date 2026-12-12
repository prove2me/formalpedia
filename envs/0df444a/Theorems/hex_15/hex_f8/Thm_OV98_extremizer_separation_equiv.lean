-- Prove2me | Theorems.hex_15.hex_f8.Thm_OV98_extremizer_separation_equiv
-- name    : OV98.extremizer_separation_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:58.861683+00:00
-- url     : https://prove2.me/theorems/15f8c126-008b-593d-98f4-956317922fdf
-- title:
--   Extremizer separation equiv: Exact equivalence of I_{n-2} > 2n/(4n-3) with Y_3 + I_{n-3} beating Y_n:
-- statement:
--   Exact equivalence of I_{n-2} > 2n/(4n-3) with Y_3 + I_{n-3} beating Y_n:
--       (4n - 3)*I > 2n  <=>  (2n - 3)*I > 2n*(1 - I).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.extremizer_separation_equiv` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1614-L1626

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.extremizer_separation_equiv (n I den : Int)
    (h1 : (4 * n - 3) * I > 2 * n * den) :
    (2 * n - 3) * I > 2 * n * (den - I) := by sorry
