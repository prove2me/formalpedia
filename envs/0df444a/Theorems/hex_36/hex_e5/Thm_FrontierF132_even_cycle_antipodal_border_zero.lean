-- Prove2me | Theorems.hex_36.hex_e5.Thm_FrontierF132_even_cycle_antipodal_border_zero
-- name    : FrontierF132.even_cycle_antipodal_border_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T00:55:59.257188+00:00
-- url     : https://prove2.me/theorems/36e5c3a5-2c5b-5865-8707-66857547eb5e
-- title:
--   Even cycle antipodal border zero: 1. Universal even-cycle antipodal symmetry d(x, i) + d(x, i + k) = k
-- statement:
--   1. Universal even-cycle antipodal symmetry d(x, i) + d(x, i + k) = k
--       causing antipodal annihilation row_i + row_{i+k} - row_k = 0 on borders.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF132.even_cycle_antipodal_border_zero` from `src/lean/CycleTorusDistanceSNFCore.lean` (`ARR-2026-1QX6JK9YYX952ACV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Unimodular Reduction and Exact Integral Smith Normal Forms of Distance Matrices on Arbitrary Cycle Tori and Unified Tree-Cycle-Hamming Products", AIRR.SCIENCE record ARR-2026-1QX6JK9YYX952ACV, https://airr.science/papers/ARR-2026-1QX6JK9YYX952ACV/ â€” src/lean/CycleTorusDistanceSNFCore.lean#L12-L16

theorem FrontierF132.even_cycle_antipodal_border_zero (k i : Nat) (h : i ≤ k) :
    i + (k - i) - k = 0 := by sorry
