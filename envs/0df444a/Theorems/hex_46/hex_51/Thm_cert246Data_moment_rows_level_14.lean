-- Prove2me | Theorems.hex_46.hex_51.Thm_cert246Data_moment_rows_level_14
-- name    : cert246Data.moment_rows_level_14
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:17:06.278913+00:00
-- url     : https://prove2.me/theorems/46514ed4-c8a9-5b6f-a30b-d76cef2ab151
-- title:
--   Active moment recurrence at level 14 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 14 moment table pass the recurrence check against the level 13 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_e9.hex_21.Def_PG246_Level13Data
import Definitions.hex_80.hex_85.Def_PG246_Level14Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_14 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift14 cert246Data.nilLevelPmask14 cert246Data.nilLevelWidth14 cert246Data.nilLevelMask14 cert246Data.nilLevelShift13 cert246Data.nilLevelPmask13 cert246Data.nilLevelWidth13 cert246Data.nilLevelMask13 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 14 cert246Data.nilLevelT14 cert246Data.nilLevelT13 t (t + 1) (t * (t + 1) / 2) = true := by sorry
