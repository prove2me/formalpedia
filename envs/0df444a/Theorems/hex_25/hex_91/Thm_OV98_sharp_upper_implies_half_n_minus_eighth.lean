-- Prove2me | Theorems.hex_25.hex_91.Thm_OV98_sharp_upper_implies_half_n_minus_eighth
-- name    : OV98.sharp_upper_implies_half_n_minus_eighth
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:46.752215+00:00
-- url     : https://prove2.me/theorems/259188c2-09cf-52de-bf38-f47f07e91d6c
-- title:
--   Sharp upper implies half n minus eighth: The sharpened upper bound implies (n-1)*I_{n-2}(n) <= n/2 - 1/8 for all n >= 4
-- statement:
--   The sharpened upper bound implies (n-1)*I_{n-2}(n) <= n/2 - 1/8 for all n >= 4
--       via exact factorization (n-1)*(16 n^3 + 12 n^2 + 11 n + 20) = 4*(4n-1)*n^3 - (n-4)*(n-5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_upper_implies_half_n_minus_eighth` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1576-L1607

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_upper_implies_half_n_minus_eighth (n : Nat) (hn : 4 ≤ n) :
    ((n : Int) - 1) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 20) ≤
    4 * (4 * (n : Int) - 1) * (n : Int) ^ 3 := by sorry
