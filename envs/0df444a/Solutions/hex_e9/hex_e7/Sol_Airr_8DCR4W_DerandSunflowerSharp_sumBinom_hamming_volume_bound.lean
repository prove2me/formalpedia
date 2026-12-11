-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.sumBinom_hamming_volume_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:13:53.710623+00:00
-- url     : https://prove2.me/submissions/432102e2-cad0-4529-85b0-0aea16a54c89

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem binom_eq_choose : ∀ n k : Nat, Airr_8DCR4W.DerandSunflowerSharp.binom n k = n.choose k
  | _, 0 => by simp [Airr_8DCR4W.DerandSunflowerSharp.binom]
  | 0, k + 1 => by simp [Airr_8DCR4W.DerandSunflowerSharp.binom]
  | n + 1, k + 1 => by
      rw [Airr_8DCR4W.DerandSunflowerSharp.binom, binom_eq_choose n k, binom_eq_choose n (k+1), Nat.choose_succ_succ]

theorem sumBinom_eq (n : Nat) : ∀ k, Airr_8DCR4W.DerandSunflowerSharp.sumBinom n k = ∑ j ∈ Finset.range (k+1), n.choose j
  | 0 => by simp [Airr_8DCR4W.DerandSunflowerSharp.sumBinom, binom_eq_choose]
  | k + 1 => by
      rw [Airr_8DCR4W.DerandSunflowerSharp.sumBinom, sumBinom_eq n k, binom_eq_choose, Finset.sum_range_succ _ (k+1)]

theorem solution (r k : Nat) (hkr : k ≤ r) :
    k ^ k * r ^ (r - k) * sumBinom r k ≤ (r + k) ^ r := by
  rw [sumBinom_eq, Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range (k+1), k ^ k * r ^ (r - k) * r.choose j ≤ k ^ j * r ^ (r - j) * r.choose j := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply Nat.mul_le_mul_right
    have : k ^ k = k ^ j * k ^ (k - j) := by rw [← pow_add]; congr 1; omega
    have h2 : r ^ (r - j) = r ^ (r - k) * r ^ (k - j) := by rw [← pow_add]; congr 1; omega
    rw [this, h2]
    have h3 : k ^ (k - j) ≤ r ^ (k - j) := Nat.pow_le_pow_left hkr _
    calc k ^ j * k ^ (k - j) * r ^ (r - k) = k ^ j * r ^ (r - k) * k ^ (k - j) := by ring
      _ ≤ k ^ j * r ^ (r - k) * r ^ (k - j) := Nat.mul_le_mul_left _ h3
      _ = k ^ j * (r ^ (r - k) * r ^ (k - j)) := by ring
  calc _ ≤ ∑ j ∈ Finset.range (k+1), k ^ j * r ^ (r - j) * r.choose j := Finset.sum_le_sum h1
    _ ≤ ∑ j ∈ Finset.range (r+1), k ^ j * r ^ (r - j) * r.choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    _ = (k + r) ^ r := (add_pow k r r).symm
    _ = (r + k) ^ r := by rw [add_comm]
