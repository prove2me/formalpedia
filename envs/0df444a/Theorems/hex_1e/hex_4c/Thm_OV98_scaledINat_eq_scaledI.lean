-- Prove2me | Theorems.hex_1e.hex_4c.Thm_OV98_scaledINat_eq_scaledI
-- name    : OV98.scaledINat_eq_scaledI
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:35.053259+00:00
-- url     : https://prove2.me/theorems/1e4cd340-c3e1-5cf9-91d1-a778a1a30210
-- title:
--   Scaled INat eq scaled I (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.scaledINat_eq_scaledI` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1483-L1496

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.scaledINat_eq_scaledI (n m : Nat) (hm : m ≤ n) :
    (scaledINat n m : Int) = scaledI (n : Int) m := by sorry
