-- Prove2me | Theorems.hex_24.hex_b3.Thm_OV82_sumRange_dvd_int
-- name    : OV82.sumRange_dvd_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:31.681872+00:00
-- url     : https://prove2.me/theorems/24b33fdc-604a-5303-8be3-05fd4c1aa498
-- title:
--   Sum Range dvd int (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRange_dvd_int` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1432-L1438

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRange_dvd_int (p : Nat) (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → (p : Int) ∣ f k) : (p : Int) ∣ sumRange f m := by sorry
