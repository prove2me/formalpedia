-- Prove2me | solution 1 for cert246Data.right_locations_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:17.877785+00:00
-- url     : https://prove2.me/submissions/95b17fc2-dd15-479c-a1dd-20bb02baedd1

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsLocationBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsLocationBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsLocationBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsLocationBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsLocationBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsLocationBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsLocationBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsLocationBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsLocationBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsLocationBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsLocationBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsLocationBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsLocationBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsLocationBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsLocationBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsLocationBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsLocationBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsLocationBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsLocationBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsLocationBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsLocationBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsLocationBlockCorrect 21 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 22) : CertRhsLocationBlockCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
