-- Prove2me | solution 1 for ThreePrimes.card_properPrimePow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:21:17.334589+00:00
-- url     : https://prove2.me/submissions/ef7932a1-b368-4e1a-9002-f2ba46d48863

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes
theorem solution (N : ℕ) :
    ((Icc 1 N).filter ProperPrimePow).card ≤ Nat.sqrt N * Nat.log 2 N := by
  have hsub : (Icc 1 N).filter ProperPrimePow ⊆
      (Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).image (fun x ↦ x.1 ^ x.2) := by
    intro a ha
    simp only [mem_filter, mem_Icc, ProperPrimePow] at ha
    obtain ⟨⟨_, haN⟩, hpp, hnp⟩ := ha
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso
        have : k = 1 := by omega
        subst this
        exact hnp (by simpa using hp)
      · exact h
    have hp2 : 2 ≤ p := hp.two_le
    simp only [mem_image, mem_product, mem_Icc, Prod.exists]
    refine ⟨p, k, ⟨⟨hp.one_le, ?_⟩, hk2, ?_⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := haN
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        _ ≤ N := haN
  calc ((Icc 1 N).filter ProperPrimePow).card
      ≤ ((Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).image (fun x ↦ x.1 ^ x.2)).card :=
        card_le_card hsub
    _ ≤ (Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).card := card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1 - 2) := by simp
    _ ≤ Nat.sqrt N * Nat.log 2 N := Nat.mul_le_mul_left _ (by omega)
