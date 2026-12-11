-- Prove2me | solution 1 for WignerMomentMagic.T07_signed_moment_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:51:59.885381+00:00
-- url     : https://prove2.me/submissions/df7b03b3-16f6-4590-ac5f-6789fdaad7d4

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) :
    sumPow 2 xs = sumPosPow 2 xs + sumNegPow 2 xs ∧
    sumPow 3 xs = sumPosPow 3 xs - sumNegPow 3 xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨ih2, ih3⟩
    simp only [sumPow, sumPosPow, sumNegPow, ipowInt, Int.mul_one]
    cases Int.decLt x 0 with
    | isTrue h =>
      simp only [h, ↓reduceIte]
      have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      have h3 : (-x) * (x * x) = -(x * (x * x)) := Int.neg_mul x (x * x)
      rw [h2, h3]
      omega
    | isFalse h =>
      simp only [h, ↓reduceIte]
      omega
