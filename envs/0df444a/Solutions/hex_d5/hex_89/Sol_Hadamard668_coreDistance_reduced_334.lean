-- Prove2me | solution 1 for Hadamard668.coreDistance_reduced_334
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:17:03.202498+00:00
-- url     : https://prove2.me/submissions/04fe0165-3649-4c8e-98cc-d473b414e33c

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_92.hex_e8.Thm_Hadamard668_coreDistance_from_pair
import Theorems.hex_16.hex_51.Thm_Hadamard668_corePairList_0_0
import Theorems.hex_d8.hex_17.Thm_Hadamard668_corePairList_0_1
import Theorems.hex_03.hex_74.Thm_Hadamard668_corePairList_0_2
import Theorems.hex_6c.hex_48.Thm_Hadamard668_corePairList_0_3
import Theorems.hex_8d.hex_86.Thm_Hadamard668_corePairList_1_1
import Theorems.hex_2e.hex_75.Thm_Hadamard668_corePairList_1_2
import Theorems.hex_7d.hex_7e.Thm_Hadamard668_corePairList_1_3
import Theorems.hex_dd.hex_2f.Thm_Hadamard668_corePairList_2_2
import Theorems.hex_e1.hex_c4.Thm_Hadamard668_corePairList_2_3
import Theorems.hex_4b.hex_af.Thm_Hadamard668_corePairList_3_3


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b i j : Nat}
    (ha : a < 4) (hb : b < 4)
    (hi : i < 166) (hj : j < 166)
    (hcond : a < b ∨ (a = b ∧ i < j)) :
    coreDistanceReducedList a i b j = 334 := by
  have hcondBool :
      (decide (a < b) || (a == b && decide (i < j))) = true := by
    rcases hcond with hab | ⟨hab, hij⟩
    · simp [hab]
    · subst b
      simp [hij]
  interval_cases a
  · interval_cases b
    · exact coreDistance_from_pair corePairList_0_0 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_0_1 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_0_2 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_0_3 hi hj hcondBool
  · interval_cases b
    · simp at hcondBool
    · exact coreDistance_from_pair corePairList_1_1 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_1_2 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_1_3 hi hj hcondBool
  · interval_cases b
    · simp at hcondBool
    · simp at hcondBool
    · exact coreDistance_from_pair corePairList_2_2 hi hj hcondBool
    · exact coreDistance_from_pair corePairList_2_3 hi hj hcondBool
  · interval_cases b
    · simp at hcondBool
    · simp at hcondBool
    · simp at hcondBool
    · exact coreDistance_from_pair corePairList_3_3 hi hj hcondBool
end Hadamard668
