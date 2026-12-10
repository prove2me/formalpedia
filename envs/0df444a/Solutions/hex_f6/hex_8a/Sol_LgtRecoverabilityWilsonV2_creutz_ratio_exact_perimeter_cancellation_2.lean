-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.creutz_ratio_exact_perimeter_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:58:52.047464+00:00
-- url     : https://prove2.me/submissions/275178e8-0469-406d-9b88-9f28d617aa26

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (c0 mu sigma R T : Int) :
    negLogWilson c0 mu sigma R T + negLogWilson c0 mu sigma (R - 1) (T - 1)
    - negLogWilson c0 mu sigma R (T - 1) - negLogWilson c0 mu sigma (R - 1) T = sigma := by
  unfold negLogWilson
  have hRT : R * T + (R - 1) * (T - 1) - R * (T - 1) - (R - 1) * T = 1 := by
    have h1 : (R - 1) * (T - 1) = R * T - R - T + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have h2 : R * (T - 1) = R * T - R := by
      rw [Int.mul_sub, Int.mul_one]
    have h3 : (R - 1) * T = R * T - T := by
      rw [Int.sub_mul, Int.one_mul]
    rw [h1, h2, h3]
    omega
  have hS : sigma * (R * T) + sigma * ((R - 1) * (T - 1))
            - sigma * (R * (T - 1)) - sigma * ((R - 1) * T) = sigma := by
    have ha : sigma * (R * T) + sigma * ((R - 1) * (T - 1))
              = sigma * (R * T + (R - 1) * (T - 1)) := (Int.mul_add sigma _ _).symm
    have hb : sigma * (R * (T - 1)) + sigma * ((R - 1) * T)
              = sigma * (R * (T - 1) + (R - 1) * T) := (Int.mul_add sigma _ _).symm
    have hc : sigma * (R * T + (R - 1) * (T - 1)) - sigma * (R * (T - 1) + (R - 1) * T)
              = sigma * ((R * T + (R - 1) * (T - 1)) - (R * (T - 1) + (R - 1) * T)) :=
      (Int.mul_sub sigma _ _).symm
    have hd : (R * T + (R - 1) * (T - 1)) - (R * (T - 1) + (R - 1) * T) = 1 := by omega
    rw [hd, Int.mul_one] at hc
    omega
  have hM : mu * (2 * (R + T)) + mu * (2 * (R - 1 + (T - 1)))
            - mu * (2 * (R + (T - 1))) - mu * (2 * (R - 1 + T)) = 0 := by
    have hlin : 2 * (R + T) + 2 * (R - 1 + (T - 1)) = 2 * (R + (T - 1)) + 2 * (R - 1 + T) := by omega
    have ha := (Int.mul_add mu (2 * (R + T)) (2 * (R - 1 + (T - 1)))).symm
    have hb := (Int.mul_add mu (2 * (R + (T - 1))) (2 * (R - 1 + T))).symm
    rw [hlin] at ha
    omega
  omega
