-- Prove2me | solution 1 for KoszulWordleCore.exact_chain_euler_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:09:24.46426+00:00
-- url     : https://prove2.me/submissions/3b125601-343d-4808-888f-2a2744f31484

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution (L : Nat) (r : Nat → Int) :
    altSumTo L (fun k => r k + r (k + 1)) = r 0 + altSign L * r (L + 1) := by
  induction L with
  | zero =>
    unfold altSumTo altSign
    simp
  | succ L ih =>
    unfold altSumTo
    rw [ih]
    have hflip : altSign (L + 1) = -altSign L := by
      unfold altSign
      by_cases h : L % 2 = 0
      · have h1 : (L + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : L % 2 = 1 := by omega
        have h1 : (L + 1) % 2 = 0 := by omega
        simp [h0, h1]
    rw [hflip, Int.neg_mul, Int.mul_add]
    have h1 : altSign L * r (L + 1) + -(altSign L * r (L + 1) + altSign L * r (L + 1 + 1)) =
        -(altSign L * r (L + 1 + 1)) := by omega
    have h2 : (-altSign L) * r (L + 1 + 1) = -(altSign L * r (L + 1 + 1)) := Int.neg_mul _ _
    rw [h2]; omega
