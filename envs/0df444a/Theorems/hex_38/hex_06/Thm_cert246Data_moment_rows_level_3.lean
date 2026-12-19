-- Prove2me | Theorems.hex_38.hex_06.Thm_cert246Data_moment_rows_level_3
-- name    : cert246Data.moment_rows_level_3
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:43:11.698241+00:00
-- url     : https://prove2.me/theorems/3806724c-90c7-5ee6-ac74-46422b09a2e1
-- title:
--   Dimension 50 moment recurrence at level 3 for all signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level $3$ moment table pass the recurrence check against the preceding level. Row $t$ begins at offset $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Row formulation for level 3.

import Definitions.hex_a4.hex_aa.Def_PG246_Level3Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_3 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift3 cert246Data.nilLevelPmask3 cert246Data.nilLevelWidth3 cert246Data.nilLevelMask3 cert246Data.nilLevelShift2 cert246Data.nilLevelPmask2 cert246Data.nilLevelWidth2 cert246Data.nilLevelMask2 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 3 cert246Data.nilLevelT3 cert246Data.nilLevelT2 t (t + 1) (t * (t + 1) / 2) = true := by sorry
