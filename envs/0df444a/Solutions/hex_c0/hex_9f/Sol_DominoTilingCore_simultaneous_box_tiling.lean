-- Prove2me | solution 1 for DominoTilingCore.simultaneous_box_tiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:44:44.583481+00:00
-- url     : https://prove2.me/submissions/e69e7223-58dc-423e-b1dc-00bf8d89bb28

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem solution (d1 d2 : Nat) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) :
    (∀ t : Nat, t < d1 * d2 → (t / d1) < d2 ∧ (t % d1) < d1 ∧ (t / d1) * d1 + (t % d1) = t) ∧
    (∀ t : Nat, t < d1 * d2 → (t / d2) < d1 ∧ (t % d2) < d2 ∧ (t / d2) * d2 + (t % d2) = t) := by
  constructor
  · intro t ht
    have hq : t / d1 < d2 := by
      have hcomm : d1 * d2 = d2 * d1 := Nat.mul_comm d1 d2
      rw [hcomm] at ht
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hr : t % d1 < d1 := Nat.mod_lt t (by omega)
    have hdiv : d1 * (t / d1) + t % d1 = t := Nat.div_add_mod t d1
    rw [Nat.mul_comm] at hdiv
    exact ⟨hq, hr, hdiv⟩
  · intro t ht
    have hq : t / d2 < d1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hr : t % d2 < d2 := Nat.mod_lt t (by omega)
    have hdiv : d2 * (t / d2) + t % d2 = t := Nat.div_add_mod t d2
    rw [Nat.mul_comm] at hdiv
    exact ⟨hq, hr, hdiv⟩
