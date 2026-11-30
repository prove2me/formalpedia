-- Prove2me | solution 1 for ThreeSum.WeightedScore.next_count_le_remaining
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:55:11.432012+00:00
-- url     : https://prove2.me/submissions/229d4502-4c75-4516-9c17-f2e510461bd2

import Definitions.hex_55.hex_fc.Def_Submission_ThreeSum_WeightedModuli
import Definitions.hex_e5.hex_be.Def_Submission_ThreeSum_ModuloCounts
import Definitions.hex_e4.hex_e4.Def_Submission_ThreeSum_WeightedScore
import Theorems.hex_21.hex_d0.Thm_ThreeSum_WeightedScore_corrections_succ
import Theorems.hex_84.hex_c6.Thm_ThreeSum_WeightedScore_corrections_le

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedScore
open Finset Arithmetic ModuloCounts WeightedModuli
open scoped BigOperators
namespace ThreeSum.WeightedScore
theorem _root_.solution (primes : ℕ → ℕ) {s q nA nB nC i : ℕ}
    (a b c : ℕ → ℤ) (hi : i < s) :
    count (joint q (primes i)) nA nB nC a b c ≤
      remaining primes s q nA nB nC a b c i := by
  have h := (corrections_le primes q nA nB nC a b c (i+1)).trans
    (Nat.mul_le_mul_right (count q nA nB nC a b c) (by omega : i+1 ≤ s))
  rw [corrections_succ] at h
  unfold remaining
  omega
end ThreeSum.WeightedScore
