-- Prove2me | solution 1 for BesselTuranWronskianV3.amos_root_calibration_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:13:53.386815+00:00
-- url     : https://prove2.me/submissions/6f2b6120-4aa9-4fcb-94cd-c66ebb19b21a

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (a x s uN uD : Int)
    (ha : 0 < a) (hx : 0 < x) (hs : 0 < s) (hsq : s * s = a * a + x * x)
    (huN : 0 < uN) (huD : 0 < uD) (hlt : uN * (a + s) < x * uD) :
    (a < s) ∧
    ((a + s) * (a + s) - x * x = 2 * a * (a + s)) ∧
    (2 * a * uN * uD < x * (uD * uD - uN * uN)) := by
  have hsa : a < s := by
    by_cases h : a < s
    · exact h
    · have hle : s ≤ a := by omega
      have h1 : s * s ≤ a * a := by
        have : 0 ≤ (a - s) * (a + s) := Int.mul_nonneg (by omega) (by omega)
        grind
      have h2 : 0 < x * x := Int.mul_pos hx hx
      omega
  have hcal : (a + s) * (a + s) - x * x = 2 * a * (a + s) := by grind
  refine ⟨hsa, hcal, ?_⟩
  -- Multiply desired inequality by (a + s) > 0:
  -- (a + s) * [x*(uD^2 - uN^2) - 2*a*uN*uD]
  --   = (x*uD - uN*(a + s)) * (uD*(a + s) + x*uN) > 0!
  have hfac : (a + s) * (x * (uD * uD - uN * uN) - 2 * a * uN * uD) =
      (x * uD - uN * (a + s)) * (uD * (a + s) + x * uN) := by grind
  have hpos : 0 < (x * uD - uN * (a + s)) * (uD * (a + s) + x * uN) := by
    have h1 : 0 < x * uD - uN * (a + s) := by omega
    have h2 : 0 < uD * (a + s) + x * uN := by
      have p1 : 0 < uD * (a + s) := Int.mul_pos huD (by omega)
      have p2 : 0 < x * uN := Int.mul_pos hx huN
      omega
    exact Int.mul_pos h1 h2
  by_cases hgoal : 2 * a * uN * uD < x * (uD * uD - uN * uN)
  · exact hgoal
  · have hle : (a + s) * (x * (uD * uD - uN * uN) - 2 * a * uN * uD) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
