-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_jointGcd_tail
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:09:49.429971+00:00
-- url     : https://prove2.me/submissions/c8efa30d-4489-43ac-a0f1-6844af6dffad

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
open Finset

namespace ShorGcdBound

private lemma dvd_fold (p a : ℕ) (xs : List ℕ) :
    p ∣ xs.foldl Nat.gcd a ↔ p ∣ a ∧ ∀ x ∈ xs, p ∣ x := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih => simp [ih, Nat.dvd_gcd_iff, and_assoc]

private lemma count_multiples (N p : ℕ) [NeZero N] (hp : 0 < p) (hdiv : p ∣ N) :
    (univ.filter fun x : ZMod N => p ∣ x.val).card ≤ N / p := by
  classical
  rw [← card_range (N / p)]
  apply card_le_card_of_injOn (fun x : ZMod N => x.val / p)
  · intro x _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hdiv]
    exact x.val_lt
  · intro x hx y hy he
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    apply ZMod.val_injective
    simpa [Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂] using congrArg (· * p) he

private lemma telescoping (n : ℕ) :
    ∑ i ∈ range n, 1 / (((i : ℝ) + 1) * (i + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring

private lemma reciprocal_squares (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, (1 / (p : ℝ)) ^ 2 ≤ 1 := by
  classical
  let g (i : ℕ) : ℝ := 1 / (((i : ℝ) + 1) * (i + 2))
  have hp2 (p : ℕ) (hp : p ∈ N.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have inj : (↑N.primeFactors : Set ℕ).InjOn (fun p => p - 2) := by
    intro p hp q hq he
    have := hp2 p hp
    have := hp2 q hq
    dsimp at he
    omega
  have subset : N.primeFactors.image (fun p => p - 2) ⊆ range N := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    have := Nat.le_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)
    apply mem_range.mpr
    omega
  calc
    _ ≤ ∑ p ∈ N.primeFactors, g (p - 2) := by
      apply sum_le_sum
      intro p hp
      dsimp [g]
      rw [Nat.cast_sub (hp2 p hp)]
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
      have hp₁ : 0 < (p : ℝ) - 2 + 1 := by linarith
      have hp₂ : 0 < (p : ℝ) - 2 + 2 := by linarith
      norm_num only [Nat.cast_ofNat]
      rw [one_div_pow]
      apply one_div_le_one_div_of_le (mul_pos hp₁ hp₂)
      nlinarith
    _ = ∑ i ∈ N.primeFactors.image (fun p => p - 2), g i := (sum_image inj).symm
    _ ≤ ∑ i ∈ range N, g i :=
      sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => by dsimp [g]; positivity)
    _ ≤ 1 := by
      rw [show (∑ i ∈ range N, g i) = _ from telescoping N]
      exact sub_le_self _ (by positivity)

theorem tail (N m : ℕ) [NeZero N] :
    ((univ.filter fun u : Fin (m + 2) → ZMod N =>
      (List.ofFn fun i => (u i).val).foldl Nat.gcd N ≠ 1).card : ℝ) / (N : ℝ) ^ (m + 2)
      ≤ (1 / 2 : ℝ) ^ m := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let bad := univ.filter fun u : Fin (m + 2) → ZMod N =>
    (List.ofFn fun i => (u i).val).foldl Nat.gcd N ≠ 1
  let box (p : ℕ) := Fintype.piFinset fun _ : Fin (m + 2) =>
    univ.filter fun x : ZMod N => p ∣ x.val
  have cover : bad ⊆ N.primeFactors.biUnion box := by
    intro u hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mem_filter.mp hu).2
    obtain ⟨hpN, hpu⟩ := (dvd_fold p N _).mp hd
    apply mem_biUnion.mpr
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hN.ne'⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_univ _, hpu _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  have card_bound : bad.card ≤ ∑ p ∈ N.primeFactors, (box p).card :=
    (card_le_card cover).trans card_biUnion_le
  have box_bound (p : ℕ) (hp : p ∈ N.primeFactors) :
      ((box p).card : ℝ) / (N : ℝ) ^ (m + 2) ≤ (1 / (p : ℝ)) ^ (m + 2) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    let s := univ.filter fun x : ZMod N => p ∣ x.val
    have hs : (s.card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by
      exact_mod_cast count_multiples N p hprime.pos hd
    have he : ((N / p : ℕ) : ℝ) * (p : ℝ) = N := by exact_mod_cast Nat.div_mul_cancel hd
    change ((Fintype.piFinset (fun _ : Fin (m + 2) => s)).card : ℝ) / _ ≤ _
    rw [Fintype.card_piFinset_const, Nat.cast_pow, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_iff₀ hn hpos).mpr
    calc
      _ ≤ ((N / p : ℕ) : ℝ) * p := mul_le_mul_of_nonneg_right hs hpos.le
      _ = 1 * N := by simpa using he
  change (bad.card : ℝ) / _ ≤ _
  calc
    _ ≤ (∑ p ∈ N.primeFactors, ((box p).card : ℝ)) / (N : ℝ) ^ (m + 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_bound
    _ = ∑ p ∈ N.primeFactors, ((box p).card : ℝ) / (N : ℝ) ^ (m + 2) := by rw [sum_div]
    _ ≤ ∑ p ∈ N.primeFactors, (1 / (p : ℝ)) ^ (m + 2) := sum_le_sum box_bound
    _ ≤ ∑ p ∈ N.primeFactors, (1 / 2 : ℝ) ^ m * (1 / (p : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro p hp
      rw [pow_add]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := by
      rw [← mul_sum]
      simpa using mul_le_mul_of_nonneg_left (reciprocal_squares N hN) (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity)

end ShorGcdBound

theorem solution (N m : ℕ) [NeZero N] :
    ((Finset.univ.filter fun u : Fin (m + 2) → ZMod N =>
      (List.ofFn fun i => (u i).val).foldl Nat.gcd N ≠ 1).card : ℝ) / (N : ℝ) ^ (m + 2)
      ≤ (1 / 2 : ℝ) ^ m :=
  ShorGcdBound.tail N m
