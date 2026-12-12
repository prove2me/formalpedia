-- Prove2me | Theorems.hex_29.hex_2b.Thm_OV82_sumRange_mod2_congr
-- name    : OV82.sumRange_mod2_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:19.601945+00:00
-- url     : https://prove2.me/theorems/292b0712-cedb-5278-8bb5-f73b012cb9fd
-- title:
--   Sum Range mod2 congr (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRange_mod2_congr` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1197-L1205

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRange_mod2_congr (f g : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = g k % 2) : sumRange f m % 2 = sumRange g m % 2 := by sorry
