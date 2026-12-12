-- Prove2me | Theorems.hex_28.hex_14.Thm_HardyCarlemanHilbertOpial_falling_variation_domination
-- name    : HardyCarlemanHilbertOpial.falling_variation_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:01:43.151614+00:00
-- url     : https://prove2.me/theorems/2814caf0-da00-5a9a-95d7-797c5decb96e
-- title:
--   Falling variation domination: Exact falling-variation domination for `y` with `y N = 0` via time reversal `z k = y (N - k)`
-- statement:
--   Exact falling-variation domination for `y` with `y N = 0` via time reversal `z k = y (N - k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.falling_variation_domination` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1332-L1365

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.falling_variation_domination (y : Nat → Int) (N : Nat) (hyN : y N = 0) :
    sum1 (fun k => (y (k - 1) + y k) * negInc y k) N ≤ (sum1 (negInc y) N) ^ 2 := by sorry
