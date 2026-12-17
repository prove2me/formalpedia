-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a375888
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:17.197773+00:00
-- url     : https://prove2.me/submissions/a585f305-fed9-4927-aa09-ef6c5c9dc0c5

import Mathlib
import Definitions.hex_9f.hex_24.Def_Sublemma_Rem_oeis_a375888

set_option autoImplicit false

open Problem

-- Argument of the merged proof by @xor2k.

namespace OMA.P_oeis_a375888

open Problem

theorem prepend {k n : ℕ} (hk : k ≠ 1) (h : InRow n (T k)) :
    InRow (n + if k < T k then 1 else 0) k := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨m + 1, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply]; exact h1
  · intro i hi
    cases i with
    | zero => simpa using hk
    | succ j => rw [Function.iterate_succ_apply]; exact h2 j (by omega)
  · rw [Finset.card_filter] at h3 ⊢
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at h3 ⊢
    rw [← h3]
    congr

theorem T_even (k : ℕ) : T (2 * k) = k := by
  unfold T; rw [if_pos (by omega)]; omega

theorem T_odd (k : ℕ) (h : k % 2 = 1) : T k = 3 * k + 1 := by
  unfold T; rw [if_neg (by omega)]

theorem double {k n : ℕ} (hk : 0 < k) (h : InRow n k) : InRow n (2 * k) := by
  have h' : InRow n (T (2 * k)) := by rw [T_even]; exact h
  have := prepend (k := 2 * k) (by omega) h'
  rw [T_even, if_neg (by omega)] at this
  exact this

theorem odd_step {k n : ℕ} (hk : k % 2 = 1) (hk1 : k ≠ 1) (h : InRow n (3 * k + 1)) :
    InRow (n + 1) k := by
  have h' : InRow n (T k) := by rw [T_odd k hk]; exact h
  have := prepend hk1 h'
  rw [T_odd k hk, if_pos (by omega)] at this
  exact this

theorem one_row : InRow 0 1 := ⟨0, rfl, by simp, by rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]⟩

theorem exists_odd (r : ℕ) : ∃ t : ℕ, t % 2 = 1 ∧ t % 3 ≠ 0 ∧ InRow r t := by
  induction r with
  | zero => exact ⟨1, by norm_num, by norm_num, one_row⟩
  | succ r ih =>
    obtain ⟨t, h2, h3, ht⟩ := ih
    have d1 := double (by omega) ht
    have d2 := double (by omega) d1
    have d3 := double (by omega) d2
    have d4 := double (by omega) d3
    have d5 := double (by omega) d4
    have d6 := double (by omega) d5
    have key : ∀ c, InRow r (c * t) → c * t % 6 = 4 ∧ c * t % 9 ≠ 1 ∧ c * t ≠ 4 →
        ∃ t : ℕ, t % 2 = 1 ∧ t % 3 ≠ 0 ∧ InRow (r + 1) t := fun c hc h =>
      ⟨(c * t - 1) / 3, by omega, by omega, odd_step (by omega) (by omega) (by convert hc using 1; omega)⟩
    rcases (by omega : t % 18 = 1 ∨ t % 18 = 5 ∨ t % 18 = 7 ∨ t % 18 = 11 ∨ t % 18 = 13 ∨
        t % 18 = 17) with h | h | h | h | h | h <;>
      first
      | exact key 8 (by convert d3 using 1; ring) (by omega)
      | exact key 16 (by convert d4 using 1; ring) (by omega)
      | exact key 32 (by convert d5 using 1; ring) (by omega)
      | exact key 64 (by convert d6 using 1; ring) (by omega)

theorem exists_m (r : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ InRow r (6 * j + 4) := by
  obtain ⟨t, h2, h3, ht⟩ := exists_odd r
  have d1 := double (by omega) ht
  have d2 := double (by omega) d1
  have d3 := double (by omega) d2
  have d4 := double (by omega) d3
  rcases (by omega : t % 3 = 1 ∨ t % 3 = 2) with h | h
  · exact ⟨(16 * t - 4) / 6, by omega, by convert d4 using 1; omega⟩
  · exact ⟨(2 * t - 4) / 6, by omega, by convert d1 using 1; omega⟩

theorem pair (r : ℕ) : ∃ k : ℕ, InRow (r + 1) k ∧ InRow (r + 1) (k + 1) := by
  obtain ⟨j, hj, hm⟩ := exists_m r
  have a1 : InRow (r + 1) (2 * j + 1) := odd_step (by omega) (by omega) (by convert hm using 1; ring)
  have a2 := double (by omega) a1
  have a3 := double (by omega) a2
  have b1 := double (by omega) hm
  have b2 := double (by omega) b1
  have b3 : InRow (r + 1) (8 * j + 4 + 1) :=
    odd_step (by omega) (by omega) (by convert b2 using 1; ring)
  exact ⟨8 * j + 4, by convert a3 using 1; ring, b3⟩
end OMA.P_oeis_a375888

theorem solution : ∀ n : ℕ, ∃ k : ℕ, InRow n k ∧ InRow n (k + 1) := by
  intro n
  cases n with
  | zero =>
    exact ⟨1, OMA.P_oeis_a375888.one_row,
      OMA.P_oeis_a375888.double (by norm_num) OMA.P_oeis_a375888.one_row⟩
  | succ r => exact OMA.P_oeis_a375888.pair r
