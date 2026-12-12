-- Prove2me | Theorems.hex_00.hex_a6.Thm_HardyCarlemanHilbertOpial_sum1_abs_inc_split
-- name    : HardyCarlemanHilbertOpial.sum1_abs_inc_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:42:35.177064+00:00
-- url     : https://prove2.me/theorems/00a6208e-22bf-57e9-935f-7aa13faabbc9
-- title:
--   Sum1 abs inc split (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_abs_inc_split` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1415-L1436

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_abs_inc_split (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) M
        = sum1 (fun k => (y (k - 1) + y k) * posInc y k) M
          + sum1 (fun k => (y (k - 1) + y k) * negInc y k) M := by sorry
