-- Prove2me | solution 1 for N4Code.W5Sum_le_W3primeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:07.097377+00:00
-- url     : https://prove2.me/submissions/8d5b8579-e329-4941-9419-2006fe5c4fd8

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_67.hex_4a.Thm_N4Code_class1_W5_subset_W3prime
import Theorems.hex_b4.hex_9e.Thm_N4Code_class1_reflection_binomial_le

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hle : count C 3 ≤ count C 6) (hpos : 0 < count C 3) :
    W5Sum C d ≤ W3primeSum C d := by
  unfold W5Sum W3primeSum
  apply Finset.sum_le_sum; intro w3 hw3
  apply Finset.sum_le_sum; intro w6 hw6
  by_cases hW : W5mem C d w3 w6
  · rw [if_pos hW]
    have hW3 : W3primeMem C d w3 w6 := class1_W5_subset_W3prime C d w3 w6 hle hW
    rw [if_pos hW3]
    rcases hW with ⟨hsum, hdiff, _hth, hw3le, _hw6le⟩
    have hcoeff : Nat.choose (count C 3) w3 * Nat.choose (count C 6) w6 ≤
        Nat.choose (count C 3) (w6 - (count C 6 - count C 3) / 2) *
          Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + w3) :=
      class1_reflection_binomial_le C w3 w6 hpar36 hle hpos hsum hdiff hw3le
    have h := Nat.mul_le_mul_right (Nat.choose (count C 5) (w5Arg C w6)) hcoeff
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  · rw [if_neg hW]
    exact Nat.zero_le _
end N4Code
