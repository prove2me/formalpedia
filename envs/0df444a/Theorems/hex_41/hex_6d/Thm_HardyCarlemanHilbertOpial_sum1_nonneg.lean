-- Prove2me | Theorems.hex_41.hex_6d.Thm_HardyCarlemanHilbertOpial_sum1_nonneg
-- name    : HardyCarlemanHilbertOpial.sum1_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:35:29.761316+00:00
-- url     : https://prove2.me/theorems/416d5c8d-b94c-55c9-8098-f871592f2c43
-- title:
--   Sum1 nonneg (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_nonneg` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L74-L81

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_nonneg {f : Nat → Int} (hf : ∀ k, 1 ≤ k → 0 ≤ f k) :
    ∀ n : Nat, 0 ≤ sum1 f n := by sorry
