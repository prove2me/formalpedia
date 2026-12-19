-- Prove2me | solution 1 for cert246Data.left_keys_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:51.326147+00:00
-- url     : https://prove2.me/submissions/a64df391-1266-417d-8a22-0265276b2763

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private theorem check0 : CertLhsKeysBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertLhsKeysBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertLhsKeysBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertLhsKeysBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertLhsKeysBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertLhsKeysBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertLhsKeysBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertLhsKeysBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertLhsKeysBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertLhsKeysBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertLhsKeysBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertLhsKeysBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertLhsKeysBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertLhsKeysBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertLhsKeysBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertLhsKeysBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertLhsKeysBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertLhsKeysBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertLhsKeysBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertLhsKeysBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertLhsKeysBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertLhsKeysBlockCorrect 21 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 22) : CertLhsKeysBlockCorrect i := by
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
