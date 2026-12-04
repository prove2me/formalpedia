-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_dvd_pair_of_card_gt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:36:59.521057+00:00
-- url     : https://prove2.me/submissions/89ef2fbf-f91f-4b57-8558-0dee69b5a325

import Mathlib

set_option autoImplicit false

private lemma odd_part_odd (x : ℕ) (hx : x ≠ 0) : ordCompl[2] x % 2 = 1 := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two hx
  omega

private lemma odd_part_le (x : ℕ) : ordCompl[2] x ≤ x := Nat.div_le_self _ _

private lemma odd_part_pos (x : ℕ) (hx : x ≠ 0) : 0 < ordCompl[2] x :=
  Nat.ordCompl_pos 2 hx

theorem solution (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by
  have hc : (Finset.Icc 1 n).card < S.card := by simpa using hcard
  have hmaps : Set.MapsTo (fun x => (ordCompl[2] x + 1) / 2) (S : Set ℕ) (Finset.Icc 1 n : Set ℕ) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    have h1 := odd_part_le x
    have h2 := odd_part_pos x (by omega)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have hx0 : x ≠ 0 := by have := Finset.mem_Icc.mp (hS hx); omega
  have hy0 : y ≠ 0 := by have := Finset.mem_Icc.mp (hS hy); omega
  have hox := odd_part_odd x hx0
  have hoy := odd_part_odd y hy0
  have heq : ordCompl[2] x = ordCompl[2] y := by omega
  have ex := Nat.ordProj_mul_ordCompl_eq_self x 2
  have ey := Nat.ordProj_mul_ordCompl_eq_self y 2
  rcases le_total (x.factorization 2) (y.factorization 2) with h | h
  · refine ⟨x, hx, y, hy, hxy, ?_⟩
    rw [← ex, ← ey, heq]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) _
  · refine ⟨y, hy, x, hx, hxy.symm, ?_⟩
    rw [← ex, ← ey, heq]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) _
