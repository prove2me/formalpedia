-- Prove2me | Theorems.hex_46.hex_69.Thm_OV98_sharp_lower_finite_base_4_to_18
-- name    : OV98.sharp_lower_finite_base_4_to_18
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:26.023783+00:00
-- url     : https://prove2.me/theorems/46690cd7-2b77-5ed9-b6fe-cf2e819e69bd
-- title:
--   Sharp lower finite base 4 to 18 (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.sharp_lower_finite_base_4_to_18` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1526-L1532

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_lower_finite_base_4_to_18 :
    checkSharpLower 4 = true ∧ checkSharpLower 5 = true ∧ checkSharpLower 6 = true ∧
    checkSharpLower 7 = true ∧ checkSharpLower 8 = true ∧ checkSharpLower 9 = true ∧
    checkSharpLower 10 = true ∧ checkSharpLower 11 = true ∧ checkSharpLower 12 = true ∧
    checkSharpLower 13 = true ∧ checkSharpLower 14 = true ∧ checkSharpLower 15 = true ∧
    checkSharpLower 16 = true ∧ checkSharpLower 17 = true ∧ checkSharpLower 18 = true := by sorry
