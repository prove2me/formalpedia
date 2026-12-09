-- Prove2me | solution 1 for DelsarteBesselKyFan.bessel_expansion_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:20:15.128531+00:00
-- url     : https://prove2.me/submissions/06cd4b2a-5a6d-4fe0-b6ad-046d7b40e610

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem solution (W S0 S1 : Int) :
    ∀ xs : List (Int × Int),
      besselResidual W S0 S1 xs =
        W * W * lenPairs xs - 2 * W * S0 * sumC xs - 2 * W * S1 * sumY xs +
        S0 * S0 * sumC2 xs + 2 * S0 * S1 * sumCY xs + S1 * S1 * sumY2 xs
  | [] => by dsimp [besselResidual, lenPairs, sumC, sumY, sumC2, sumCY, sumY2]; omega
  | (c, y) :: xs => by
    have ih := solution W S0 S1 xs
    dsimp [besselResidual, lenPairs, sumC, sumY, sumC2, sumCY, sumY2]
    have hterm : (W - S0 * c - S1 * y) * (W - S0 * c - S1 * y) =
        W * W - 2 * W * S0 * c - 2 * W * S1 * y +
        S0 * S0 * (c * c) + 2 * S0 * S1 * (c * y) + S1 * S1 * (y * y) := by
      have s1 : (W - S0 * c - S1 * y) * (W - S0 * c - S1 * y) =
          (W - S0 * c) * (W - S0 * c) - (W - S0 * c) * (S1 * y) - (S1 * y) * (W - S0 * c) +
          (S1 * y) * (S1 * y) := by
        have pA : (W - S0 * c - S1 * y) * (W - S0 * c - S1 * y) =
            (W - S0 * c) * (W - S0 * c - S1 * y) - (S1 * y) * (W - S0 * c - S1 * y) :=
          Int.sub_mul (W - S0 * c) (S1 * y) (W - S0 * c - S1 * y)
        have pB : (W - S0 * c) * (W - S0 * c - S1 * y) =
            (W - S0 * c) * (W - S0 * c) - (W - S0 * c) * (S1 * y) :=
          Int.mul_sub (W - S0 * c) (W - S0 * c) (S1 * y)
        have pC : (S1 * y) * (W - S0 * c - S1 * y) =
            (S1 * y) * (W - S0 * c) - (S1 * y) * (S1 * y) :=
          Int.mul_sub (S1 * y) (W - S0 * c) (S1 * y)
        rw [pA, pB, pC]; omega
      have s2 : (W - S0 * c) * (W - S0 * c) = W * W - 2 * W * S0 * c + S0 * S0 * (c * c) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have k1 : W * (S0 * c) = W * S0 * c := (Int.mul_assoc W S0 c).symm
        have k2 : S0 * c * W = W * S0 * c := by
          rw [Int.mul_comm (S0 * c) W, Int.mul_assoc W S0 c]
        have k3 : S0 * c * (S0 * c) = S0 * S0 * (c * c) := by
          rw [Int.mul_assoc S0 c (S0 * c), Int.mul_left_comm c S0 c, ← Int.mul_assoc S0 S0 (c * c)]
        have k4 : 2 * W * S0 * c = 2 * (W * S0 * c) := by
          rw [Int.mul_assoc 2 W S0, Int.mul_assoc 2 (W * S0) c]
        rw [k1, k2, k3, k4]; omega
      have s3 : (W - S0 * c) * (S1 * y) = W * S1 * y - S0 * S1 * (c * y) := by
        rw [Int.sub_mul]
        have k1 : W * (S1 * y) = W * S1 * y := (Int.mul_assoc W S1 y).symm
        have k2 : S0 * c * (S1 * y) = S0 * S1 * (c * y) := by
          rw [Int.mul_assoc S0 c (S1 * y), Int.mul_left_comm c S1 y, ← Int.mul_assoc S0 S1 (c * y)]
        rw [k1, k2]
      have s4 : (S1 * y) * (W - S0 * c) = W * S1 * y - S0 * S1 * (c * y) := by
        rw [Int.mul_comm (S1 * y) (W - S0 * c), s3]
      have s5 : (S1 * y) * (S1 * y) = S1 * S1 * (y * y) := by
        rw [Int.mul_assoc S1 y (S1 * y), Int.mul_left_comm y S1 y, ← Int.mul_assoc S1 S1 (y * y)]
      have k5 : 2 * W * S1 * y = 2 * (W * S1 * y) := by
        rw [Int.mul_assoc 2 W S1, Int.mul_assoc 2 (W * S1) y]
      have k6 : 2 * S0 * S1 * (c * y) = 2 * (S0 * S1 * (c * y)) := by
        rw [Int.mul_assoc 2 S0 S1, Int.mul_assoc 2 (S0 * S1) (c * y)]
      rw [s1, s2, s3, s4, s5, k5, k6]; omega
    rw [ih, hterm]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
