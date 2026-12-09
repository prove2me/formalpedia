-- Prove2me | solution 1 for EvenKPathQuadratic.thm1_sherman_morrison_and_rowsum_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:24:27.735158+00:00
-- url     : https://prove2.me/submissions/30c9e1cc-ca72-4a82-87ae-195eafd8473b

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem solution (k t : Int) :
    ((1 + k) * (1 + k * (t - 1)) - k * k * (t - 1) = 1 + k * t) ∧
    ((t - 1) * (1 + k) + (1 - k * (t - 1)) = t) ∧
    (k * t * ((k - 1) * t + 1) = (k - 1) * t * (1 + k * t) + t) := by
  have h1 : (1 + k) * (1 + k * (t - 1)) - k * k * (t - 1) = 1 + k * t := by
    calc (1 + k) * (1 + k * (t - 1)) - k * k * (t - 1)
        = (1 + k * (t - 1) + k * (1 + k * (t - 1))) - k * k * (t - 1) := by
            rw [Int.add_mul, Int.one_mul]
      _ = (1 + k * (t - 1) + (k + k * (k * (t - 1)))) - k * k * (t - 1) := by
            rw [Int.mul_add, Int.mul_one]
      _ = (1 + k * (t - 1) + k + k * k * (t - 1)) - k * k * (t - 1) := by
            rw [Int.mul_assoc k k (t - 1)]; omega
      _ = 1 + k * (t - 1) + k := by omega
      _ = 1 + (k * t - k) + k := by rw [Int.mul_sub, Int.mul_one]
      _ = 1 + k * t := by omega
  have h2 : (t - 1) * (1 + k) + (1 - k * (t - 1)) = t := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm (t - 1) k]; omega
  have h3 : k * t * ((k - 1) * t + 1) = (k - 1) * t * (1 + k * t) + t := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    have hcomm : k * t * ((k - 1) * t) = (k - 1) * t * (k * t) := Int.mul_comm _ _
    rw [hcomm, Int.sub_mul, Int.one_mul]; omega
  exact ⟨h1, h2, h3⟩
