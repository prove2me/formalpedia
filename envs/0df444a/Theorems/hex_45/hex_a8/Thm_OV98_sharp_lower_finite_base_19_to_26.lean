-- Prove2me | Theorems.hex_45.hex_a8.Thm_OV98_sharp_lower_finite_base_19_to_26
-- name    : OV98.sharp_lower_finite_base_19_to_26
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:35.136841+00:00
-- url     : https://prove2.me/theorems/45a8088f-498f-5a64-aab6-b39d905fbc70
-- title:
--   Sharp lower finite base 19 to 26 (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.sharp_lower_finite_base_19_to_26` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1534-L1538

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_lower_finite_base_19_to_26 :
    checkSharpLower 19 = true ∧ checkSharpLower 20 = true ∧ checkSharpLower 21 = true ∧
    checkSharpLower 22 = true ∧ checkSharpLower 23 = true ∧ checkSharpLower 24 = true ∧
    checkSharpLower 25 = true ∧ checkSharpLower 26 = true := by sorry
