-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a292782
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:29.285808+00:00
-- url     : https://prove2.me/submissions/4aae8b05-8d0a-4017-b60c-ae47798dcf70

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib
import Definitions.hex_fe.hex_d5.Def_Sublemma_Rem_oeis_a292782

set_option autoImplicit false

open Problem

/-!
# Alternating powers and the two divisors of A292782

Translation by half a block gives one divisor. Reflection about an odd center gives a second,
coprime divisor; at odd n it works modulo n², since (n-k)^(2n) and k^(2n) agree to first order in n.

Source: https://oeis.org/A292782. Credit: @Solitude1312
-/

open Problem

namespace OMA.A292782

def T (R : Type*) [CommRing R] (l e : ℕ) : R := ∑ k ∈ Finset.range l, (-1 : R) ^ k * (k : R) ^ e

lemma C (m l e : ℕ) : ((T ℤ l e : ℤ) : ZMod m) = T (ZMod m) l e := by simp [T]

lemma D (m l e : ℕ) : (m : ℤ) ∣ T ℤ l e ↔ T (ZMod m) l e = 0 := by
  rw [← C, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma tr (m e : ℕ) : T (ZMod m) (2 * m) e = (1 + (-1) ^ m) * T (ZMod m) m e := by
  rw [T, T, two_mul, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pow_add, Nat.cast_add, ZMod.natCast_self, zero_add]
  ring

lemma hb (m e : ℕ) (hm : 0 < m) : (m : ℤ) ∣ T ℤ (2 * m) e := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [D, tr]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · obtain ⟨c, hc⟩ := ih j (by omega) (by omega)
      rw [pow_mul, neg_one_sq, one_pow, ← C, hc,
        show (1 + 1 : ZMod (2 * j)) * ((j * c : ℤ) : ZMod (2 * j)) = (2 * j : ℕ) * c by push_cast; ring,
        ZMod.natCast_self, zero_mul]
    · simp [pow_succ, pow_mul]

lemma rf {R : Type*} [CommRing R] (q e : ℕ) (hq : Odd q)
    (hp : ∀ k ≤ q, ((q - k : ℕ) : R) ^ e = (k : R) ^ e) : T R (q + 1) e = 0 := by
  refine Finset.sum_involution (fun k _ => q - k) (fun k hk => ?_) (fun k hk _ => ?_)
    (fun k _ => ?_) (fun k hk => ?_) <;> simp only [Finset.mem_range] at *
  · rw [hp k (by omega)]
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow, (Nat.Odd.sub_even (by omega) hq h).neg_one_pow]; ring
    · rw [h.neg_one_pow, (Nat.Odd.sub_odd hq h).neg_one_pow]; ring
  · obtain ⟨u, rfl⟩ := hq; omega
  all_goals omega

lemma ns {R : Type*} [CommRing R] (x z : R) (hz : z ^ 2 = 0) (t : ℕ) :
    (x + z) ^ (t + 1) = x ^ (t + 1) + ((t : R) + 1) * x ^ t * z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (x + z), ih, pow_succ x (t + 1), pow_succ x t]
    push_cast
    linear_combination ((t : R) + 1) * x ^ t * hz

lemma br (q n : ℕ) (hq : Odd q) : (q : ℤ) ∣ T ℤ (q + 1) (2 * n) :=
  (D ..).2 <| rf q _ hq fun k hk => by
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, pow_mul, neg_sq, ← pow_mul]

lemma sq (n : ℕ) (hn : Odd n) : ((n ^ 2 : ℕ) : ℤ) ∣ T ℤ n (2 * n) := by
  have hz : (n : ZMod (n ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨j, hj⟩ : ∃ j, j + 1 = n := ⟨n - 1, by obtain ⟨u, rfl⟩ := hn; omega⟩
  have h := rf (R := ZMod (n ^ 2)) n (2 * n) hn fun k hk => by
    have := ns ((k : ZMod (n ^ 2)) ^ 2) (-(2 * n * k)) (by linear_combination 4 * k ^ 2 * hz) j
    rw [hj, show (j : ZMod (n ^ 2)) + 1 = n by rw [← hj]; push_cast; rfl] at this
    rw [Nat.cast_sub hk, pow_mul, pow_mul, show ((n : ZMod (n ^ 2)) - k) ^ 2 = k ^ 2 + -(2 * n * k) by
      linear_combination hz, this]
    linear_combination (-2 * k * ((k : ZMod (n ^ 2)) ^ 2) ^ j) * hz
  rw [D]
  simpa [T, Finset.sum_range_succ, pow_mul, hz, hn.pos.ne'] using h

end OMA.A292782

open OMA.A292782 in
theorem solution : ∀ n : ℕ, 2 ≤ n →
    (((n * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) ∧
    (Odd n → ((n ^ 2 * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) := by
  intro n hn
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨?_, fun h => absurd h (by simp)⟩
    have h2 := br (2 * t - 1) (2 * t) ⟨t - 1, by omega⟩
    rw [show 2 * t - 1 + 1 = 2 * t by omega] at h2
    rw [show 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos],
      Nat.cast_mul]
    exact dvd_mul_of_dvd_right ((show IsCoprime (t : ℤ) (2 * t - 1 : ℕ) from ⟨2, -1, by omega⟩).mul_dvd
      (hb t _ (by omega)) h2) _
  · have ht : (t : ℤ) ∣ T ℤ (2 * t + 1) (2 * (2 * t + 1)) := by
      rw [T, Finset.sum_range_succ]
      exact dvd_add (hb t _ (by omega))
        ((dvd_pow (Int.natCast_dvd_natCast.2 (dvd_mul_left t 2)) (by omega)).mul_left _)
    have := dvd_mul_of_dvd_right ((show IsCoprime (t : ℤ) ((2 * t + 1) ^ 2 : ℕ) from
      ⟨-4 * t - 4, 1, by push_cast; ring⟩).mul_dvd ht (sq _ ⟨t, rfl⟩)) ((-1) ^ (2 * t + 1 + 1))
    have hf (x : ℕ) : x * (2 * t + 1 - 1) / 2 = t * x := by
      rw [Nat.add_sub_cancel, show x * (2 * t) = 2 * (t * x) by ring, Nat.mul_div_cancel_left _ two_pos]
    rw [hf, hf]
    push_cast at this ⊢
    exact ⟨(mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)).trans this, fun _ => this⟩
