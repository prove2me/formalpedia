-- Prove2me | solution 1 for P05_SphereCharge
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T03:49:17.23103+00:00
-- url     : https://prove2.me/submissions/15f2db5d-d051-496b-8fd9-52e869aa5f35

import Definitions.hex_13.hex_0f.Def_P05_SphereChargeModel

namespace P05Sphere

theorem charged (q M a b G : Int)
    (moment : G = (6 - q) * M - (4 * q + 6) * a - (2 * q + 4) * b)
    (isolated : G ≥ 2 * M - 4 * (a + b)) :
    (4 - q) * M ≥ (4 * q + 2) * a + 2 * q * b := by
  simp only [Int.sub_mul, Int.add_mul] at *
  omega

theorem noLargeAlphabet (q M a b : Int) (q5 : q ≥ 5) (m : M > 0)
    (a0 : a ≥ 0) (b0 : b ≥ 0)
    (h : (4 - q) * M ≥ (4 * q + 2) * a + 2 * q * b) : False := by
  have lhs : (4 - q) * M < 0 := Int.mul_neg_of_neg_of_pos (by omega) m
  have ha : (4 * q + 2) * a ≥ 0 := Int.mul_nonneg (by omega) a0
  have hb : 2 * q * b ≥ 0 := Int.mul_nonneg (by omega) b0
  omega

theorem equalityAlphabetFour (M a b : Int) (a0 : a ≥ 0) (b0 : b ≥ 0)
    (h : (4 - 4) * M ≥ (4 * 4 + 2) * a + 2 * 4 * b) : a = 0 ∧ b = 0 := by
  omega

end P05Sphere

open P05Sphere

theorem solution : P05Sphere.Statement :=
  ⟨charged, noLargeAlphabet, equalityAlphabetFour⟩
