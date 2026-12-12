-- Prove2me | solution 1 for HarmonicFrameUncertainty.delta1_variance_defect_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:40:37.242661+00:00
-- url     : https://prove2.me/submissions/5e006d02-8583-4e68-925b-130d36bd6115

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_39.hex_0e.Thm_HarmonicFrameUncertainty_sumDevSq_expand

open HarmonicFrameUncertainty

theorem solution (xs : List Int) :
    sumDevSq (xs.length : Int) (sumLin xs) xs =
      (xs.length : Int) * ((xs.length : Int) * sumSq xs - sumLin xs * sumLin xs) := by
  have h := sumDevSq_expand (xs.length : Int) (sumLin xs) xs
  rw [h]
  have a1 : (xs.length : Int) * ((xs.length : Int) * sumSq xs - sumLin xs * sumLin xs) =
      (xs.length : Int) * (xs.length : Int) * sumSq xs -
      (xs.length : Int) * (sumLin xs * sumLin xs) := by
    rw [Int.mul_sub, Int.mul_assoc]
  have a2 : 2 * (xs.length : Int) * sumLin xs * sumLin xs =
      (xs.length : Int) * (sumLin xs * sumLin xs) +
      (xs.length : Int) * (sumLin xs * sumLin xs) := by
    have b1 : 2 * (xs.length : Int) * sumLin xs * sumLin xs =
        2 * ((xs.length : Int) * (sumLin xs * sumLin xs)) := by
      rw [Int.mul_assoc 2 (xs.length : Int) (sumLin xs),
          Int.mul_assoc 2 ((xs.length : Int) * sumLin xs) (sumLin xs),
          Int.mul_assoc (xs.length : Int) (sumLin xs) (sumLin xs)]
    rw [b1, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  omega
