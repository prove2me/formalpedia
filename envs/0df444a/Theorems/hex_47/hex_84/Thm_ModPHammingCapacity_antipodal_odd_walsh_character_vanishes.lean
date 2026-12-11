-- Prove2me | Theorems.hex_47.hex_84.Thm_ModPHammingCapacity_antipodal_odd_walsh_character_vanishes
-- name    : ModPHammingCapacity.antipodal_odd_walsh_character_vanishes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:57.279467+00:00
-- url     : https://prove2.me/theorems/47842a5c-c8c1-526a-9334-99688e1673a9
-- title:
--   Antipodal odd walsh character vanishes: Theorem 12: Antipodal Odd-Weight Walsh Character Vanishing on F_2^n (Theorem 3.1(3))
-- statement:
--   Theorem 12: Antipodal Odd-Weight Walsh Character Vanishing on F_2^n (Theorem 3.1(3)).
--       For ANY odd p, ANY n, ANY antipodally invariant function f : (Fin n → Bool) → Int
--       (f(x_bar) ≡ f(x) mod p), and ANY odd-weight character u : Fin n → Bool, the full
--       Walsh-Hadamard coefficient walshTransform f u vanishes modulo p.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ModPHammingCapacity.antipodal_odd_walsh_character_vanishes` from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1365-L1405

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.antipodal_odd_walsh_character_vanishes (n p : Nat) (hp_odd : p % 2 = 1)
    (f : (Fin n → Bool) → Int)
    (hanti : ∀ x : Fin n → Bool, f (bitComplVec x) % (p : Int) = f x % (p : Int))
    (u : Fin n → Bool) (hu_odd : hamWeightVec u % 2 = 1) :
    walshTransform f u % (p : Int) = 0 := by sorry
