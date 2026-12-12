-- Prove2me | Theorems.hex_30.hex_6c.Thm_OV82_binom_prime_sub_one_mod
-- name    : OV82.binom_prime_sub_one_mod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:00.528852+00:00
-- url     : https://prove2.me/theorems/306c68ca-fe47-568f-bc1c-90581c4ab8af
-- title:
--   Binom prime sub one mod: Universal Mod-p Binomial Congruence for `n = p - 1` (`p` prime):
-- statement:
--   Universal Mod-p Binomial Congruence for `n = p - 1` (`p` prime):
--   For every prime `p` and every `0 ≤ k ≤ p - 1`, `p ∣ (C(p - 1, k) - (-1)^k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_prime_sub_one_mod` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1391-L1430

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_prime_sub_one_mod (p : Nat) (hp : IsPrime p) :
    ∀ k, k ≤ p - 1 → (p : Int) ∣ ((binom (p - 1) k : Int) - altSign k) := by sorry
