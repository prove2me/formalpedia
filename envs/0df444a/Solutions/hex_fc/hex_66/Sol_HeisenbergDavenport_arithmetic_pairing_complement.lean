-- Prove2me | solution 1 for HeisenbergDavenport.arithmetic_pairing_complement
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:05:19.197832+00:00
-- url     : https://prove2.me/submissions/7c974d93-8ffd-40ec-b4a9-12c5e92869e0

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (s1 s2 : Int)
    (hsum : (s1 + s2) % pInt k = 0) (hne : (-s1) % pInt k ≠ 0) :
    ((-s1) % pInt k) + ((-s2) % pInt k) = pInt k := by
  have hp : 0 < pInt k := by unfold pInt; omega
  generalize pInt k = p at *
  have a1 := Int.emod_nonneg (-s1) (by omega : p ≠ 0)
  have a2 := Int.emod_nonneg (-s2) (by omega : p ≠ 0)
  have b1 := Int.emod_lt_of_pos (-s1) hp
  have b2 := Int.emod_lt_of_pos (-s2) hp
  have hd : p ∣ (-s1) % p + (-s2) % p := by
    have h0 : p ∣ -s1 + -s2 := by
      have := Int.dvd_of_emod_eq_zero hsum
      have h2 : -s1 + -s2 = -(s1 + s2) := by omega
      rw [h2]; exact Int.dvd_neg.mpr this
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.add_emod]; exact Int.emod_eq_zero_of_dvd h0
  obtain ⟨q, hq⟩ := hd
  rcases (by omega : q ≤ 0 ∨ q = 1 ∨ 2 ≤ q) with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ p)
    rw [Int.mul_zero] at this; omega
  · subst h; rw [Int.mul_one] at hq; omega
  · have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ p)
    omega
