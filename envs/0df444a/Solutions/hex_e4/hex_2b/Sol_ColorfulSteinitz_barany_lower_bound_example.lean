-- Prove2me | solution 1 for ColorfulSteinitz.barany_lower_bound_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:51:07.720628+00:00
-- url     : https://prove2.me/submissions/584faf77-e094-42dd-b220-9fb8d32e1e8c

import Mathlib

open Finset

theorem solution (d : ℕ) (hd : 1 ≤ d)
    (π : Fin d → Equiv.Perm (Fin (2 * d))) (c : Fin (2 * d)) :
    (d : ℝ) / 2 ≤ ∑ t : Fin d, |∑ j : Fin d,
      (if ((π j c : Fin (2 * d)) : ℕ) < d then
        (if ((π j c : Fin (2 * d)) : ℕ) = (t : ℕ) then (1 : ℝ) else 0)
      else -(1 / (d : ℝ)))| := by
  classical
  set s : Fin d → ℕ := fun j => ((π j c : Fin (2 * d)) : ℕ) with hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  -- q = number of rows whose entry is -e/d; n t = number equal to e_t
  set q : ℝ := ∑ j : Fin d, (if d ≤ s j then (1 : ℝ) else 0) with hq
  set n : Fin d → ℝ := fun t => ∑ j : Fin d, (if s j = (t : ℕ) then (1 : ℝ) else 0) with hn
  have hterm : ∀ t : Fin d, ∑ j : Fin d,
      (if s j < d then (if s j = (t : ℕ) then (1 : ℝ) else 0) else -(1 / (d : ℝ))) =
      n t - q / d := by
    intro t
    simp only [hn, hq, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases h1 : s j < d
    · have : ¬ d ≤ s j := by omega
      simp [h1, this]
    · have h2 : s j ≠ (t : ℕ) := by have := t.2; omega
      have : d ≤ s j := by omega
      simp [h1, h2, this]
  simp only [hs] at hterm
  rw [Finset.sum_congr rfl (fun t _ => by rw [hterm t])]
  -- basic facts
  have hq0 : 0 ≤ q := sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have hqd : q ≤ d := by
    calc q ≤ ∑ _j : Fin d, (1 : ℝ) := sum_le_sum (fun j _ => by split_ifs <;> norm_num)
      _ = d := by simp
  have hnnat : ∀ t, n t = 0 ∨ 1 ≤ n t := by
    intro t
    have : n t = ((univ.filter (fun j : Fin d => s j = (t : ℕ))).card : ℝ) := by
      simp only [hn, Finset.sum_boole]
    rw [this]
    rcases Nat.eq_zero_or_pos (univ.filter (fun j : Fin d => s j = (t : ℕ))).card with h | h
    · left; rw [h]; simp
    · right; exact_mod_cast h
  have hn0 : ∀ t, 0 ≤ n t := fun t => sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have hsumn : ∑ t, n t = d - q := by
    simp only [hn, hq]
    rw [Finset.sum_comm]
    have : ∀ j : Fin d, ∑ t : Fin d, (if s j = (t : ℕ) then (1 : ℝ) else 0) =
        1 - (if d ≤ s j then (1 : ℝ) else 0) := by
      intro j
      by_cases h : s j < d
      · have hx : ∑ t : Fin d, (if s j = (t : ℕ) then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨s j, h⟩]
          · simp
          · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h'.symm)
          · simp
        rw [hx, if_neg (by omega)]; ring
      · have hx : ∑ t : Fin d, (if s j = (t : ℕ) then (1 : ℝ) else 0) = 0 := by
          apply sum_eq_zero; intro t _; rw [if_neg]; have := t.2; omega
        rw [hx, if_pos (by omega)]; ring
    rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib]
    simp
  -- per-coordinate lower bound
  have hper : ∀ t, n t * (1 - q / d) + (if n t = 0 then q / d else 0) ≤ |n t - q / d| := by
    intro t
    have hqd1 : q / d ≤ 1 := by rw [div_le_one hdpos]; exact hqd
    have hqd0 : 0 ≤ q / d := div_nonneg hq0 hdpos.le
    rcases hnnat t with h | h
    · rw [h, if_pos rfl]; simp [abs_of_nonneg hqd0]
    · rw [if_neg (by linarith)]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  -- count of zero coordinates
  set Z : ℝ := ∑ t : Fin d, (if n t = 0 then (1 : ℝ) else 0) with hZ
  have hZq : q ≤ Z := by
    have h1 : ∑ t : Fin d, (if n t = 0 then (0 : ℝ) else 1) ≤ ∑ t, n t := by
      apply sum_le_sum; intro t _
      rcases hnnat t with h | h
      · rw [if_pos h, h]
      · rw [if_neg (by linarith)]; exact h
    have h2 : Z + ∑ t : Fin d, (if n t = 0 then (0 : ℝ) else 1) = d := by
      rw [hZ, ← sum_add_distrib]
      simp only [show ∀ t : Fin d, ((if n t = 0 then (1 : ℝ) else 0) +
        (if n t = 0 then (0 : ℝ) else 1)) = 1 from fun t => by split_ifs <;> norm_num]
      simp
    linarith
  calc (d : ℝ) / 2 ≤ (d - q) * (1 - q / d) + q * (q / d) := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        have : (d - q) * (1 - q / d) + q * (q / d) = ((d - q) ^ 2 + q ^ 2) / d := by
          field_simp
        rw [this, div_mul_eq_mul_div, le_div_iff₀ hdpos]
        nlinarith [sq_nonneg ((d : ℝ) - 2 * q)]
    _ ≤ (d - q) * (1 - q / d) + Z * (q / d) := by
        have : 0 ≤ q / d := div_nonneg hq0 hdpos.le
        nlinarith
    _ = ∑ t, (n t * (1 - q / d) + (if n t = 0 then q / d else 0)) := by
        rw [sum_add_distrib, ← sum_mul, hsumn, hZ, sum_mul]
        congr 1
        refine sum_congr rfl (fun t _ => ?_)
        split_ifs <;> ring
    _ ≤ ∑ t, |n t - q / d| := sum_le_sum (fun t _ => hper t)
