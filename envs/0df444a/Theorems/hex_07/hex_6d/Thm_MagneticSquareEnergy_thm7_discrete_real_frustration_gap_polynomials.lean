-- Prove2me | Theorems.hex_07.hex_6d.Thm_MagneticSquareEnergy_thm7_discrete_real_frustration_gap_polynomials
-- name    : MagneticSquareEnergy.thm7_discrete_real_frustration_gap_polynomials
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:34:33.159983+00:00
-- url     : https://prove2.me/theorems/076dcba5-7015-568d-846b-f3a9745c5f48
-- title:
--   Thm7 discrete real frustration gap polynomials: Theorem 7 (Unconditional Discrete Real Frustration Stability Gap Polynomials, All `n >= 4`)
-- statement:
--   Theorem 7 (Unconditional Discrete Real Frustration Stability Gap Polynomials, All `n >= 4`).
--     With `s0 = (n - 1) + 4*(n - 2)/(n + 2) = ((n + 3)*(n + 2) - 16)/(n + 2)`,
--     `L_hi = ((n - 1)*(n + 2) - 4)/(n + 2)`, `M_hi = ((n + 1)*(n + 2) - 8)/(n + 2)`,
--     and `M_hi - L_hi = 2*n / (n + 2)`:
--     1. `M_hi^2 - (n - 1)*s0 = 4*(n - 2)^2 / (n + 2)^2 > 0`,
--     2. `(n*(n - 1) - s0) - (L_hi^2 + (M_hi - L_hi)^2) = 8*(n - 2) / (n + 2)^2 > 0`,
--     3. Case 2: `2*n*(n - 1)*(n + 2) - (n + 1)*((n + 3)*(n + 2) - 16) = (n - 4)*n^2 + n + 10 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm7_discrete_real_frustration_gap_polynomials` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L204-L315

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm7_discrete_real_frustration_gap_polynomials (n : Int) (hn : 4 ≤ n) :
    let d := n + 2
    let s0_num := (n + 3) * d - 16
    let L_num := (n - 1) * d - 4
    let M_num := (n + 1) * d - 8
    (M_num - L_num = 2 * n) ∧
    (M_num * M_num - (n - 1) * d * s0_num = 4 * (n - 2) * (n - 2)) ∧
    (n * (n - 1) * d * d - d * s0_num - (L_num * L_num + (2 * n) * (2 * n)) = 8 * (n - 2)) ∧
    (2 * n * (n - 1) * d - (n + 1) * s0_num = (n - 4) * (n * n) + n + 10) ∧
    (0 < 4 * (n - 2) * (n - 2)) ∧
    (0 < 8 * (n - 2)) ∧
    (0 < (n - 4) * (n * n) + n + 10) := by sorry
