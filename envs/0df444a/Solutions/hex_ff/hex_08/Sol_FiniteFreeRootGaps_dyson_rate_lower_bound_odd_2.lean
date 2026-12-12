-- Prove2me | solution 2 for FiniteFreeRootGaps.dyson_rate_lower_bound_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:16:33.332587+00:00
-- url     : https://prove2.me/submissions/dc9bd213-b398-4f73-9ec9-69b118ead43b

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
import Theorems.hex_c9.hex_cf.Thm_FiniteFreeRootGaps_int_mul_le_mul_of_nonneg

open FiniteFreeRootGaps

theorem solution (L R m : Nat) (hodd : L + R + 2 = 2 * m + 1) :
    4 * ((L + 1) * (R + 1)) + 1 ≤ (2 * m + 1) * (2 * m + 1) := by
  have hdiff_sq : 1 ≤ ((L : Int) - R) * ((L : Int) - R) := by
    by_cases hpos : 0 < (L : Int) - R
    · have h1 : (1 : Int) ≤ (L : Int) - R := by omega
      exact int_mul_le_mul_of_nonneg (by omega) (by omega) h1 h1
    · have h1 : (1 : Int) ≤ (R : Int) - L := by omega
      have hsq : 1 ≤ ((R : Int) - L) * ((R : Int) - L) :=
        int_mul_le_mul_of_nonneg (by omega) (by omega) h1 h1
      have heq : ((R : Int) - L) * ((R : Int) - L) = ((L : Int) - R) * ((L : Int) - R) := by
        have : (R : Int) - L = -((L : Int) - R) := by omega
        rw [this, Int.neg_mul_neg]
      rwa [heq] at hsq
  have hid : ((L : Int) + R + 2) * ((L : Int) + R + 2) - 4 * (((L : Int) + 1) * ((R : Int) + 1)) =
             ((L : Int) - R) * ((L : Int) - R) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm (R : Int) (L : Int)]
    omega
  have hcast_d : ((L : Int) + R + 2) = 2 * (m : Int) + 1 := by omega
  rw [hcast_d] at hid
  have hint : 4 * (((L : Int) + 1) * ((R : Int) + 1)) + 1 ≤ (2 * (m : Int) + 1) * (2 * (m : Int) + 1) := by
    omega
  have hcast : ((4 * ((L + 1) * (R + 1)) + 1 : Nat) : Int) ≤
               (((2 * m + 1) * (2 * m + 1) : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using hint
  exact Int.ofNat_le.mp hcast
