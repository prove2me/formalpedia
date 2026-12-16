-- Prove2me | solution 1 for Gambini2026.lem_dominance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:34:09.488509+00:00
-- url     : https://prove2.me/submissions/283e20bf-d2b2-4f80-9593-12208c6b47c9

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
open Gambini2026

theorem solution (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ) (r : ℕ) (D : ℤ) (a : ℤ) (n : ℕ)
    (hlow : ∀ j < r, f.coeff j = 0) (hc : f.coeff r ≠ 0)
    (hD : ∀ j, r < j → f.coeff j ≠ 0 → -D ≤ padicValRat p (f.coeff j))
    (ha : ¬ (p : ℤ) ∣ a) (hn : D + padicValRat p (f.coeff r) < n) :
    padicValRat p (f.eval ((a : ℚ) * (p : ℚ) ^ n)) = r * n + padicValRat p (f.coeff r) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have H : ∀ (s : Finset ℕ) (F : ℕ → ℚ) (V : ℤ), (∀ i ∈ s, F i = 0 ∨ V < padicValRat p (F i)) →
      (∑ i ∈ s, F i = 0 ∨ V < padicValRat p (∑ i ∈ s, F i)) := by
    intro s F V
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert b s hb ih =>
      intro hs
      rw [Finset.sum_insert hb]
      have h1 := hs b (Finset.mem_insert_self _ _)
      have h2 := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      by_cases hsum : F b + ∑ i ∈ s, F i = 0
      · exact Or.inl hsum
      right
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd (by rw [h1, h2, add_zero]) hsum
        · rwa [h1, zero_add]
      · rcases h2 with h2 | h2
        · rwa [h2, add_zero]
        · exact lt_of_lt_of_le (lt_min h1 h2) (padicValRat.min_le_padicValRat_add hsum)
  have ha0 : (a : ℚ) ≠ 0 := by
    intro h
    have : a = 0 := by exact_mod_cast h
    exact ha (this ▸ dvd_zero _)
  have hp0 : ((p : ℚ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hx0 : (a : ℚ) * (p : ℚ) ^ n ≠ 0 := mul_ne_zero ha0 hp0
  have hva : padicValRat p ((a : ℚ) * (p : ℚ) ^ n) = n := by
    rw [padicValRat.mul ha0 hp0, padicValRat.pow, padicValRat.self hp1, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd ha]
    simp
  have hterm : ∀ i, f.coeff i ≠ 0 → padicValRat p (f.coeff i * ((a : ℚ) * (p : ℚ) ^ n) ^ i) =
      padicValRat p (f.coeff i) + i * n := by
    intro i hi
    rw [padicValRat.mul hi (pow_ne_zero _ hx0), padicValRat.pow, hva]
  have hr : r < f.natDegree + 1 := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.eval_eq_sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr)]
  have hT0 : f.coeff r * ((a : ℚ) * (p : ℚ) ^ n) ^ r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hx0)
  have hvT := hterm r hc
  have hR := H ((Finset.range (f.natDegree + 1)).erase r) (fun i => f.coeff i * ((a : ℚ) * (p : ℚ) ^ n) ^ i)
    (padicValRat p (f.coeff r * ((a : ℚ) * (p : ℚ) ^ n) ^ r)) (by
      intro i hi
      have hir : i ≠ r := Finset.ne_of_mem_erase hi
      by_cases hci : f.coeff i = 0
      · left
        simp [hci]
      rcases lt_or_gt_of_ne hir with h | h
      · exact absurd (hlow i h) hci
      right
      rw [hterm i hci, hvT]
      have h4 := hD i h hci
      have h3 : (r : ℤ) * n + n ≤ (i : ℤ) * n := by
        have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
        have h5 : (((r + 1) * n : ℕ) : ℤ) ≤ ((i * n : ℕ) : ℤ) := by exact_mod_cast this
        push_cast [add_mul] at h5
        linarith
      linarith)
  by_cases hR0 : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase r, f.coeff i * ((a : ℚ) * (p : ℚ) ^ n) ^ i = 0
  · rw [hR0, add_zero, hvT]
    push_cast
    ring
  · have hlt := hR.resolve_left hR0
    have hTR : f.coeff r * ((a : ℚ) * (p : ℚ) ^ n) ^ r +
        ∑ i ∈ (Finset.range (f.natDegree + 1)).erase r, f.coeff i * ((a : ℚ) * (p : ℚ) ^ n) ^ i ≠ 0 := by
      intro h
      have h6 : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase r, f.coeff i * ((a : ℚ) * (p : ℚ) ^ n) ^ i =
          -(f.coeff r * ((a : ℚ) * (p : ℚ) ^ n) ^ r) := by linarith
      rw [h6, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    rw [padicValRat.add_eq_of_lt hTR hT0 hR0 hlt, hvT]
    push_cast
    ring


