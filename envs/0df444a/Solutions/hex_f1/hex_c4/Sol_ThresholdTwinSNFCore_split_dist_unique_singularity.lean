-- Prove2me | solution 1 for ThresholdTwinSNFCore.split_dist_unique_singularity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:43:13.403703+00:00
-- url     : https://prove2.me/submissions/e951552c-71df-4298-b512-8b484105e294

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a : Int) - 2) * ((b : Int) - 2) = 2 ↔ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  constructor
  · intro h
    by_cases h1 : a ≤ 2
    · have : a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl <;> omega
    · by_cases h2 : a = 3
      · subst h2; left; constructor; rfl; omega
      · by_cases h3 : a = 4
        · subst h3; right; constructor; rfl; omega
        · have ha5 : (3 : Int) ≤ (a : Int) - 2 := by omega
          by_cases hb2 : b ≤ 2
          · have : b = 1 ∨ b = 2 := by omega
            rcases this with rfl | rfl <;> omega
          · have hb1 : (1 : Int) ≤ (b : Int) - 2 := by omega
            have hmul : (3 : Int) ≤ ((a : Int) - 2) * ((b : Int) - 2) := by
              have hle := Int.mul_le_mul_of_nonneg_right ha5 (by omega : (0 : Int) ≤ (b : Int) - 2)
              omega
            omega
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
