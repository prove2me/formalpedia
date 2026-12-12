-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.chord_concavity_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:29:27.763689+00:00
-- url     : https://prove2.me/submissions/3adec2b7-2d1e-419d-98a2-100093311fe6

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_b4.hex_1f.Thm_PEnergyVectorChromaticSharp_chord_cross_ind

open PEnergyVectorChromaticSharp

theorem solution
    (a c : Nat) (A s B : Int) (hA : 0 ≤ A) (hAs : A ≤ s) (hsB : s ≤ B) :
    (B ^ a - A ^ a) * s ^ (a + c) + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a)
      ≤ (B ^ (a + c) - A ^ (a + c)) * s ^ a := by
  have hchain := chord_cross_ind a A s B hA hAs hsB c
  have halg :
      (B ^ (a + c) - A ^ (a + c)) * s ^ a
        - ((B ^ a - A ^ a) * s ^ (a + c) + (B ^ (a + c) * A ^ a - A ^ (a + c) * B ^ a))
      = (B ^ (a + c) - s ^ (a + c)) * (s ^ a - A ^ a)
        - (B ^ a - s ^ a) * (s ^ (a + c) - A ^ (a + c)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : B ^ a * s ^ (a + c) = s ^ (a + c) * B ^ a := Int.mul_comm _ _
    have t2 : A ^ a * s ^ (a + c) = s ^ (a + c) * A ^ a := Int.mul_comm _ _
    have t4 : A ^ (a + c) * B ^ a = B ^ a * A ^ (a + c) := Int.mul_comm _ _
    have t5 : s ^ a * s ^ (a + c) = s ^ (a + c) * s ^ a := Int.mul_comm _ _
    have t6 : s ^ a * A ^ (a + c) = A ^ (a + c) * s ^ a := Int.mul_comm _ _
    rw [t1, t2, t4, t5, t6]; omega
  omega
