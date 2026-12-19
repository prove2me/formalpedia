-- Prove2me | solution 1 for BoundedRandDistortion.claim_B_2_pruned_bound_15
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:04:48.700634+00:00
-- url     : https://prove2.me/submissions/69e73172-4972-4414-919b-eb4bec10d015

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
import Theorems.hex_3a.hex_be.Thm_BoundedRandDistortion_claim_B_1_pruned_regular_bound

open BoundedRandDistortion

private theorem log_bounds (k : ℕ) (hk : 7 ≤ k) : 0 < Lk k ∧ Lk k ≤ 1 / 8 := by
  have h : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  unfold Lk
  refine ⟨div_pos (Real.log_pos (by linarith)) hp, (div_le_iff₀ hp).mpr ?_⟩
  rw [show (k : ℝ) / 4 = (k / 8 : ℝ) * 2 by ring,
    Real.log_mul (by positivity) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < (k / 8 : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem solution (k : ℕ) (hk : 7 ≤ k) :
    (1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) *
      (4 / (1 / 2 + 1 / 9 * Lk k) - 3) ≤ 15 := by
  obtain ⟨hx, hx'⟩ := log_bounds k hk
  obtain ⟨h₁, h₂⟩ := claim_B_1_pruned_regular_bound k hk
  have ht : 0 < 1 / 2 + 1 / 9 * Lk k := by positivity
  have ha : 0 ≤ 4 / (1 / 2 + 1 / 9 * Lk k) - 3 := by
    rw [sub_nonneg, le_div_iff₀ ht]
    linarith
  have hb : 4 / (1 / 2 + 1 / 9 * Lk k) - 3 ≤ 5 := by
    rw [sub_le_iff_le_add, div_le_iff₀ ht]
    linarith
  exact (mul_le_mul (h₁.trans h₂) hb ha (by norm_num)).trans (by norm_num)
