-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a321580
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:49.710484+00:00
-- url     : https://prove2.me/submissions/212f2ddc-1b4b-49b7-b91c-69c78eb31dcf

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Sublemma_Rem_oeis_a321580

set_option autoImplicit false

open Problem

namespace Problem

open Classical

def p (k i : ℕ) := if i < k / 2 then 2 * i + 1 else 2 * (i - k / 2)

lemma it (k j i : ℕ) : (shuffle k)^[j] (· + 1) i = (p k)^[j] i + 1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih]
    unfold shuffle p; split_ifs <;> rfl

lemma ev (k : ℕ) (h : k % 2 = 0) (j : ℕ) :
    ∀ i < k, (p k)^[j] i < k ∧ (p k)^[j] i + 1 ≡ 2 ^ j * (i + 1) [MOD k + 1] := by
  induction j with
  | zero => exact fun i hi => ⟨hi, by simp [Nat.ModEq]⟩
  | succ j ih =>
    intro i hi
    have q : p k i < k ∧ p k i + 1 ≡ 2 * (i + 1) [MOD k + 1] := by
      unfold p Nat.ModEq; split_ifs
      · exact ⟨by omega, by ring_nf⟩
      · rw [show 2 * (i + 1) = 2 * (i - k / 2) + 1 + (k + 1) by omega, Nat.add_mod_right]; omega
    obtain ⟨a, b⟩ := ih _ q.1
    rw [Function.iterate_succ_apply]
    exact ⟨a, b.trans (by rw [pow_succ, mul_assoc]; exact q.2.mul_left _)⟩

lemma iq (k : ℕ) : InSeq k ↔ 1 ≤ k ∧ DividesTwoPowAddOne (k + 1) := by
  simp only [InSeq, it]
  refine ⟨fun ⟨hk, j, _, hr⟩ => ⟨hk, ?_⟩, fun ⟨hk, j, hd⟩ => ⟨hk, ?_⟩⟩
  · rcases (by omega : k = 1 ∨ k % 2 = 0 ∨ k % 2 = 1 ∧ 1 < k) with rfl | h | h
    · exact ⟨0, by norm_num⟩
    · have := hr 0 (by omega) ▸ (ev k h j 0 (by omega)).2
      norm_num at this
      exact ⟨j, Nat.modEq_zero_iff_dvd.1 ((this.add_right 1).symm.trans (by simp [Nat.ModEq]))⟩
    · have := hr (k - 1) (by omega)
      rw [Function.iterate_fixed (show p k (k - 1) = k - 1 by unfold p; split_ifs <;> omega)] at this
      omega
  · have hj : 1 < k → j ≠ 0 := by rintro _ rfl; have := Nat.le_of_dvd (by norm_num) hd; norm_num at this; omega
    rcases (by omega : k = 1 ∨ k % 2 = 0 ∨ k % 2 = 1 ∧ 1 < k) with rfl | h | h
    · exact ⟨1, le_rfl, fun i hi => by interval_cases i; rfl⟩
    · refine ⟨j, Nat.pos_of_ne_zero (hj (by omega)), fun i hi => ?_⟩
      obtain ⟨a, b⟩ := ev k h j i hi
      have := Nat.modEq_zero_iff_dvd.2 (hd.mul_right (i + 1))
      rw [add_one_mul] at this
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega)
        (Nat.modEq_zero_iff_dvd.1 ((b.add_right (i + 1)).trans this)) (by omega)
      omega
    · have : 2 ∣ 2 ^ j + 1 := (Nat.dvd_of_mod_eq_zero (by omega : (k + 1) % 2 = 0)).trans hd
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hj h.2)
      rw [pow_succ] at this; omega

theorem r : (∀ n : ℕ, 1 ≤ n → a n = A014657 (n + 1) - 1) := by
  intro n hn
  have hi : {k | InSeq k}.Infinite := Set.infinite_of_forall_exists_gt fun b =>
    ⟨2 ^ b, (iq _).2 ⟨Nat.one_le_two_pow, b, dvd_rfl⟩, Nat.lt_two_pow_self⟩
  have h := Nat.nth_mem_of_infinite hi (n - 1)
  have c := Nat.count_nth_of_infinite hi (n - 1)
  rw [iq] at h
  obtain ⟨x, hx⟩ : ∃ x, Nat.nth InSeq (n - 1) = x + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h.1).symm⟩
  rw [hx] at h c
  have := Nat.nth_count h.2
  have d1 : DividesTwoPowAddOne 1 := ⟨0, one_dvd _⟩
  have d0 : ¬DividesTwoPowAddOne 0 := fun ⟨j, h⟩ => by simp at h
  simp [Nat.count_succ', iq, d1, d0] at this c
  unfold a A014657
  rw [hx, show n + 1 - 1 = n - 1 + 1 by omega, ← c, this]
  omega

end Problem

theorem solution : ∀ n : ℕ, 1 ≤ n → a n = A014657 (n + 1) - 1 := Problem.r
