-- Prove2me | solution 1 for MacWilliamsChi2Coding.apriori_plotkin_shortened_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:33:55.939357+00:00
-- url     : https://prove2.me/submissions/9200dc32-3b74-47e1-82b9-2ddd87dd4372

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q Qm n twoA2 : Int) :
    let M := q * Qm
    q * n * (M * n * (q - 1)) * (Qm - 1)
    - M * (n * (q - 1) * (M - 1 - n * (q - 1)) + (M - 1) * twoA2)
    = (M - 1) * (M * (q - 1) * n * (n - 1) - M * twoA2) := by
  intro M
  have hM : M = q * Qm := rfl
  have hleft1 : q * n * (M * n * (q - 1)) * (Qm - 1) =
      M * (n * (q - 1)) * (q * Qm * n - q * n) := by
    have hqn : (q * n) * (Qm - 1) = q * Qm * n - q * n := by
      rw [Int.mul_sub, Int.mul_one]
      have hb : q * n * Qm = q * Qm * n := by
        rw [Int.mul_assoc, Int.mul_comm n Qm, ← Int.mul_assoc]
      rw [hb]
    calc
      q * n * (M * n * (q - 1)) * (Qm - 1)
          = (M * (n * (q - 1))) * (q * n) * (Qm - 1) := by
              rw [Int.mul_comm (q * n) (M * n * (q - 1)), Int.mul_assoc M n (q - 1)]
      _   = M * (n * (q - 1)) * ((q * n) * (Qm - 1)) := Int.mul_assoc _ _ _
      _   = M * (n * (q - 1)) * (q * Qm * n - q * n) := by rw [hqn]
  have hleft2 : M * (n * (q - 1) * (M - 1 - n * (q - 1)) + (M - 1) * twoA2) =
      M * (n * (q - 1)) * (M - 1 - n * (q - 1)) + (M - 1) * (M * twoA2) := by
    rw [Int.mul_add]
    have ha : M * (n * (q - 1) * (M - 1 - n * (q - 1))) =
        M * (n * (q - 1)) * (M - 1 - n * (q - 1)) := (Int.mul_assoc _ _ _).symm
    have hb : M * ((M - 1) * twoA2) = (M - 1) * (M * twoA2) := by
      rw [← Int.mul_assoc, Int.mul_comm M (M - 1), Int.mul_assoc]
    rw [ha, hb]
  have hcomb :
      M * (n * (q - 1)) * (q * Qm * n - q * n) -
      M * (n * (q - 1)) * (M - 1 - n * (q - 1)) =
      M * (n * (q - 1)) * ((M - 1) * (n - 1)) := by
    rw [← Int.mul_sub]
    have hbr : (q * Qm * n - q * n) - (M - 1 - n * (q - 1)) = (M - 1) * (n - 1) := by
      have hsub1 : n * (q - 1) = n * q - n * 1 := Int.mul_sub _ _ _
      have hsub2 : (M - 1) * (n - 1) = M * n - M * 1 - (1 * n - 1 * 1) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : n * q = q * n := Int.mul_comm _ _
      have hMn : q * Qm * n = M * n := by rw [← hM]
      rw [hsub1, hsub2, hc, hMn]
      omega
    rw [hbr]
  have hrhs : (M - 1) * (M * (q - 1) * n * (n - 1) - M * twoA2) =
      M * (n * (q - 1)) * ((M - 1) * (n - 1)) - (M - 1) * (M * twoA2) := by
    rw [Int.mul_sub]
    have hre : (M - 1) * (M * (q - 1) * n * (n - 1)) =
        M * (n * (q - 1)) * ((M - 1) * (n - 1)) := by
      have ha : M * (q - 1) * n = M * (n * (q - 1)) := by
        rw [Int.mul_assoc M (q - 1) n, Int.mul_comm (q - 1) n]
      rw [ha, ← Int.mul_assoc (M - 1) (M * (n * (q - 1))) (n - 1),
          Int.mul_comm (M - 1) (M * (n * (q - 1))), Int.mul_assoc]
    rw [hre]
  rw [hleft1, hleft2, hrhs]
  omega
