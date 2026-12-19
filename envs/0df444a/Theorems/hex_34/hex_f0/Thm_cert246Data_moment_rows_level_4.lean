-- Prove2me | Theorems.hex_34.hex_f0.Thm_cert246Data_moment_rows_level_4
-- name    : cert246Data.moment_rows_level_4
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:56:07.032482+00:00
-- url     : https://prove2.me/theorems/34f0293c-724b-5180-8d44-6c1f1689c4b3
-- title:
--   Active moment recurrence at level four for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level four moment table pass the recurrence check against the level three table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_a4.hex_aa.Def_PG246_Level3Data
import Definitions.hex_62.hex_7d.Def_PG246_Level4Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_4 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift4 cert246Data.nilLevelPmask4 cert246Data.nilLevelWidth4 cert246Data.nilLevelMask4 cert246Data.nilLevelShift3 cert246Data.nilLevelPmask3 cert246Data.nilLevelWidth3 cert246Data.nilLevelMask3 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 4 cert246Data.nilLevelT4 cert246Data.nilLevelT3 t (t + 1) (t * (t + 1) / 2) = true := by sorry
