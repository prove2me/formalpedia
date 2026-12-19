-- Prove2me | solution 1 for cert246Data.moment_rows_level_2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:41:29.300231+00:00
-- url     : https://prove2.me/submissions/0f8033d2-d997-44a0-89c4-8be516b04599

import Definitions.hex_e4.hex_5f.Def_PG246_Level2Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem solution (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift2 cert246Data.nilLevelPmask2 cert246Data.nilLevelWidth2 cert246Data.nilLevelMask2 cert246Data.nilLevelShift1 cert246Data.nilLevelPmask1 cert246Data.nilLevelWidth1 cert246Data.nilLevelMask1 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 2 cert246Data.nilLevelT2 cert246Data.nilLevelT1 t (t + 1) (t * (t + 1) / 2) = true := by
  interval_cases t <;> exact Eq.refl true
