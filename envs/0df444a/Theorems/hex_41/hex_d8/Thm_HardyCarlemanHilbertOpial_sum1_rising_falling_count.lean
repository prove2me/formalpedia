-- Prove2me | Theorems.hex_41.hex_d8.Thm_HardyCarlemanHilbertOpial_sum1_rising_falling_count
-- name    : HardyCarlemanHilbertOpial.sum1_rising_falling_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:41:53.85416+00:00
-- url     : https://prove2.me/theorems/41d8307a-5169-532b-9d7d-2444cfdcf857
-- title:
--   Sum1 rising falling count (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_rising_falling_count` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1406-L1413

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_rising_falling_count (y : Nat → Int) :
    ∀ M : Nat, sum1 (isRising y) M + sum1 (isFalling y) M = (M : Int) := by sorry
