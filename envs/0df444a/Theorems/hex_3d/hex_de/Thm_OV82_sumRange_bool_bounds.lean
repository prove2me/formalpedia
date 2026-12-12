-- Prove2me | Theorems.hex_3d.hex_de.Thm_OV82_sumRange_bool_bounds
-- name    : OV82.sumRange_bool_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:38.351512+00:00
-- url     : https://prove2.me/theorems/3dde1acf-f847-514e-9b8d-7d8623d24fa3
-- title:
--   Sum Range bool bounds (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRange_bool_bounds` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1440-L1450

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRange_bool_bounds (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) :
    0 ≤ sumRange g m ∧ sumRange g m ≤ (m : Int) + 1 := by sorry
