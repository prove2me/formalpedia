-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.sumBinom_hamming_volume_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:35:51.367145+00:00
-- url     : https://prove2.me/submissions/3faed299-9972-47b8-8294-c9f17d777958

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_85.hex_4b.Thm_Airr_8DCR4W_DerandSunflowerSharp_binomPowSum_full
import Theorems.hex_a6.hex_df.Thm_Airr_8DCR4W_DerandSunflowerSharp_binomPowSum_mono
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (r k : Nat) (hkr : k ≤ r) :
    k ^ k * r ^ (r - k) * sumBinom r k ≤ (r + k) ^ r := by
  have hprefix : ∀ j : Nat, j ≤ k →
      k ^ k * r ^ (r - k) * sumBinom r j ≤ binomPowSum r k r j := by
    intro j
    induction j with
    | zero =>
      intro _
      unfold sumBinom binomPowSum
      rw [binom_zero_right, Nat.mul_one, Nat.one_mul]
      have hpow : k ^ k ≤ r ^ k := Nat.pow_le_pow_left hkr k
      have hmul := Nat.mul_le_mul_right (r ^ (r - k)) hpow
      rw [← Nat.pow_add] at hmul
      have hadd : k + (r - k) = r := by omega
      rw [hadd] at hmul
      exact hmul
    | succ i ih =>
      intro hle
      have h1 := ih (by omega)
      unfold sumBinom binomPowSum
      rw [Nat.mul_add]
      have hterm : k ^ k * r ^ (r - k) * binom r (i + 1) ≤
          binom r (i + 1) * k ^ (i + 1) * r ^ (r - (i + 1)) := by
        have hksplit : k ^ k = k ^ (i + 1) * k ^ (k - (i + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hrsplit : r ^ (r - (i + 1)) = r ^ (k - (i + 1)) * r ^ (r - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hcomp : k ^ (k - (i + 1)) ≤ r ^ (k - (i + 1)) := Nat.pow_le_pow_left hkr _
        have hmul1 : k ^ (i + 1) * k ^ (k - (i + 1)) * r ^ (r - k) ≤
            k ^ (i + 1) * r ^ (k - (i + 1)) * r ^ (r - k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcomp)
        rw [← hksplit, Nat.mul_assoc (k ^ (i + 1)), ← hrsplit] at hmul1
        have hmul2 := Nat.mul_le_mul_left (binom r (i + 1)) hmul1
        rw [Nat.mul_comm (binom r (i + 1)) (k ^ k * r ^ (r - k)),
            ← Nat.mul_assoc (binom r (i + 1))] at hmul2
        exact hmul2
      exact Nat.add_le_add h1 hterm
  have h1 := hprefix k (Nat.le_refl k)
  have h2 := binomPowSum_mono r k r k r hkr
  have h3 := binomPowSum_full k r r
  rw [Nat.add_comm k r] at h3
  rw [h3] at h2
  exact Nat.le_trans h1 h2
