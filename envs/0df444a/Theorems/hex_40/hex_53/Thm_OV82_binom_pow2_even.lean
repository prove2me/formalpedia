-- Prove2me | Theorems.hex_40.hex_53.Thm_OV82_binom_pow2_even
-- name    : OV82.binom_pow2_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:12.332697+00:00
-- url     : https://prove2.me/theorems/405374b0-2349-5512-83c3-a1827c69f474
-- title:
--   Binom pow2 even: Universal Mod-2 Lucas Congruence for `n = 2^a`:
-- statement:
--   Universal Mod-2 Lucas Congruence for `n = 2^a`:
--   For every `a : Nat` and `1 ≤ k < 2^a`, `C(2^a, k)` is even.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_pow2_even` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1144-L1157

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_pow2_even (a k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ a) :
    binom (2 ^ a) k % 2 = 0 := by sorry
