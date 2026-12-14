-- Prove2me | solution 1 for RecoveringBandits.lemma_4_part_1_prefix
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:04.028662+00:00
-- url     : https://prove2.me/submissions/f4c3ef5d-70e9-4d80-b136-83c2cf3fb8d3

import Mathlib
import Definitions.hex_c2.hex_f4.Def_RecoveringBandits_roundUp

open RecoveringBandits

theorem solution (j : ℕ) (hj : 1 ≤ j) (n : ℕ) (d : Fin n → ℕ) (hmono : Monotone d)
    (hD : ∀ k, d k ∈ Dj j) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n)
    (hle : ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < m), 1 / (d k : ℝ) ≤ 1)
    (hgt : 1 < ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < m + 1), 1 / (d k : ℝ)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < m), 1 / (d k : ℝ) = 1 := by
  let t : Fin n := ⟨m, hmn⟩
  let S := Finset.univ.filter (fun k : Fin n => (k : ℕ) < m)
  have hbase : 0 < 2 * j - 1 := by omega
  have hpos (k : Fin n) : 0 < (d k : ℝ) := by
    obtain ⟨a, ha⟩ := hD k
    rw [ha]
    positivity
  -- The common factor cancels, so period order implies exponent order.
  have hdvd (k : Fin n) (hk : k ∈ S) : d k ∣ d t := by
    have hkt : k < t := (Finset.mem_filter.mp hk).2
    have h := hmono hkt.le
    obtain ⟨a, ha⟩ := hD k
    obtain ⟨b, hb⟩ := hD t
    rw [ha, hb] at h ⊢
    have hab : a ≤ b := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
      (Nat.le_of_mul_le_mul_left h hbase)
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hab)
  -- Scaling by the next period makes the prefix an integer.
  let A := ∑ k ∈ S, d t / d k
  have hscale : (∑ k ∈ S, 1 / (d k : ℝ)) * (d t : ℝ) = (A : ℝ) := by
    unfold A
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [one_div, ← div_eq_inv_mul, div_eq_iff (hpos k).ne']
    exact_mod_cast (Nat.div_mul_cancel (hdvd k hk)).symm
  have hins : Finset.univ.filter (fun k : Fin n => (k : ℕ) < m + 1) = insert t S := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t, S]
    omega
  have ht : t ∉ S := by simp [S, t]
  rw [hins, Finset.sum_insert ht] at hgt
  have lo := mul_le_mul_of_nonneg_right hle (hpos t).le
  have hi := mul_lt_mul_of_pos_right hgt (hpos t)
  rw [hscale, one_mul] at lo
  rw [one_mul, add_mul, one_div, inv_mul_cancel₀ (hpos t).ne', hscale] at hi
  have h₁ : A ≤ d t := by exact_mod_cast lo
  have h₂ : d t < 1 + A := by exact_mod_cast hi
  have heq : A = d t := by omega
  apply mul_right_cancel₀ (hpos t).ne'
  rw [hscale, heq, one_mul]
