-- Prove2me | Theorems.hex_48.hex_08.Thm_OV82_sumRangeNat_mod2_congr
-- name    : OV82.sumRangeNat_mod2_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:07.902759+00:00
-- url     : https://prove2.me/theorems/48081a72-fb27-574c-b2eb-13981022cbdb
-- title:
--   Sum Range Nat mod2 congr (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRangeNat_mod2_congr` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1061-L1070

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRangeNat_mod2_congr (f g : Nat → Nat) (m : Nat)
    (h : ∀ j, j ≤ m → f j % 2 = g j % 2) :
    sumRangeNat f m % 2 = sumRangeNat g m % 2 := by sorry
