-- Prove2me | solution 1 for BesselTuranWronskianV3.amos_calibration_implies_turan_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:13:36.663643+00:00
-- url     : https://prove2.me/submissions/48ea5f49-f6f7-4dcf-96c1-a600cc7da110

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (mN mD uN uD xN xD : Int)
    (hmD : 0 < mD) (hm_ge1 : mD ≤ mN)
    (huN : 0 < uN) (huD : 0 < uD) (hxN : 0 < xN) (hxD : 0 < xD)
    (hAmos : (2 * mN + mD) * uN * uD * xD < (uD * uD - uN * uN) * xN * mD) :
    let u2 := uN * uN
    let ud2 := uD * uD
    let Sminus3c := (u2 + ud2) * xN - 3 * uN * uD * xD
    let Pminus2m1c := (ud2 - u2) * xN * mD - (2 * mN + mD) * uN * uD * xD
    let rhsCleared := 2 * mN * (mN + mD) * mD *
        (Sminus3c * Pminus2m1c + (2 * mN + mD) * (uN * uD * xD) * (uN * uD * xD))
    (0 < Sminus3c) ∧ (0 < Pminus2m1c) ∧ (0 < rhsCleared) := by
  have hP : 0 < (uD * uD - uN * uN) * xN * mD - (2 * mN + mD) * uN * uD * xD := by omega
  have hS : 0 < (uN * uN + uD * uD) * xN - 3 * uN * uD * xD := by
    have h1 : 3 * mD ≤ 2 * mN + mD := by omega
    have h2 : 0 < uN * uD * xD := Int.mul_pos (Int.mul_pos huN huD) hxD
    have h3 : 3 * mD * (uN * uD * xD) ≤ (2 * mN + mD) * (uN * uD * xD) := by
      have : 0 ≤ ((2 * mN + mD) - 3 * mD) * (uN * uD * xD) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h4 : 0 < 2 * (uN * uN) * xN * mD :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos huN huN)) hxN) hmD
    have h5 : 0 < mD * ((uN * uN + uD * uD) * xN - 3 * uN * uD * xD) := by grind
    by_cases hs : 0 < (uN * uN + uD * uD) * xN - 3 * uN * uD * xD
    · exact hs
    · have : mD * ((uN * uN + uD * uD) * xN - 3 * uN * uD * xD) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  refine ⟨hS, hP, ?_⟩
  have hprod1 : 0 < ((uN * uN + uD * uD) * xN - 3 * uN * uD * xD) *
      ((uD * uD - uN * uN) * xN * mD - (2 * mN + mD) * uN * uD * xD) :=
    Int.mul_pos hS hP
  have hprod2 : 0 < (2 * mN + mD) * (uN * uD * xD) * (uN * uD * xD) := by
    have h1 : 0 < 2 * mN + mD := by omega
    have h3 : 0 < uN * uD * xD := Int.mul_pos (Int.mul_pos huN huD) hxD
    exact Int.mul_pos (Int.mul_pos h1 h3) h3
  have hpre : 0 < 2 * mN * (mN + mD) * mD :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hmD
  exact Int.mul_pos hpre (by omega)
