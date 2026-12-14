-- Prove2me | solution 1 for SecretaryAdvice.Samples.greedy_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:08.519099+00:00
-- url     : https://prove2.me/submissions/9eb22bd0-4935-44d9-bfed-c3d7200150ff

import Mathlib
import Definitions.hex_11.hex_61.Def_SecretaryAdvice_Samples_LP

open Finset SecretaryAdvice.Samples

private lemma greedy_formula (n k i s : ℕ) :
    greedyU n k i s = max 0 (aCoef n k s -
      ∑ j ∈ Ioc i n, ∑ r ∈ Icc s k, greedyU n k j r * cCoef j r i s) := by
  rw [greedyU]
  split
  · rename_i h
    rw [Ioc_eq_empty_of_le h, sum_empty, sub_zero, max_eq_right]
    unfold aCoef
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  · rw [sum_attach (Ioc i n) (fun j =>
      ∑ r ∈ Icc s k, greedyU n k j r * cCoef j r i s)]

private lemma greedy_nonneg (n k i s : ℕ) : 0 ≤ greedyU n k i s := by
  rw [greedy_formula]
  exact le_max_left _ _

private lemma coef_step (j r i s : ℕ) (hsr : s ≤ r) (hi : 1 ≤ i) :
    cCoef j r (i + 1) s ≤ cCoef j r i s := by
  obtain _ | m := i
  · omega
  simp only [cCoef, if_pos hsr, Nat.add_sub_cancel, prod_Icc_succ_top (Nat.succ_pos m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => by positivity)
  apply (div_le_one (by positivity)).mpr
  exact (add_le_add_left (Nat.cast_le.mpr hsr) _).trans (le_add_of_nonneg_right zero_le_one)

theorem solution (n k s : ℕ) (hs : s ≤ k) (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    greedyU n k i s ≤ greedyU n k (i + 1) s := by
  -- The same comparison works when either summation interval is empty.
  clear hs hin
  rw [greedy_formula n k i s, greedy_formula n k (i + 1) s]
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  calc
    _ ≤ ∑ j ∈ Ioc (i + 1) n, ∑ r ∈ Icc s k, greedyU n k j r * cCoef j r i s := by
      refine sum_le_sum fun j _ => sum_le_sum fun r hr => ?_
      exact mul_le_mul_of_nonneg_left (coef_step j r i s (mem_Icc.mp hr).1 hi)
        (greedy_nonneg n k j r)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.le_succ i))
        fun j _ _ => sum_nonneg fun r hr => mul_nonneg (greedy_nonneg n k j r) ?_
      rw [cCoef, if_pos (mem_Icc.mp hr).1]
      exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
