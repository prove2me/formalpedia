-- Prove2me | Theorems.hex_0c.hex_b6.Thm_OV82_binom_pow2_sub_one_odd
-- name    : OV82.binom_pow2_sub_one_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:54.579688+00:00
-- url     : https://prove2.me/theorems/0cb663ea-b4bf-5558-8577-e8909cd52d6a
-- title:
--   Binom pow2 sub one odd: Universal Mod-2 Lucas Congruence for `n = 2^a - 1`:
-- statement:
--   Universal Mod-2 Lucas Congruence for `n = 2^a - 1`:
--   For every `a, k : Nat` with `k ≤ 2^a - 1`, `C(2^a - 1, k)` is odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_pow2_sub_one_odd` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1091-L1142

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_pow2_sub_one_odd (a : Nat) :
    ∀ k, k ≤ 2 ^ a - 1 → binom (2 ^ a - 1) k % 2 = 1 := by sorry
