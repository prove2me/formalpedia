-- Prove2me | Theorems.hex_0f.hex_22.Thm_cert246Data_moment_rows_last_three
-- name    : cert246Data.moment_rows_last_three
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:49:39.278115+00:00
-- url     : https://prove2.me/theorems/0f227972-5cd7-5237-9d3d-856ea8608806
-- title:
--   The last three active moment transitions in dimension 50
-- statement:
--   In each of the $272$ triangular rows the packed moment tables at levels $22$, $23$ and $24$ pass their active transition checks against the immediately preceding tables.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean, combined for the final three levels.

import Definitions.hex_e2.hex_8c.Def_PG246_LastLevelsData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_last_three (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift22 cert246Data.nilLevelPmask22 cert246Data.nilLevelWidth22 cert246Data.nilLevelMask22 cert246Data.nilLevelShift21 cert246Data.nilLevelPmask21 cert246Data.nilLevelWidth21 cert246Data.nilLevelMask21 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 22 cert246Data.nilLevelT22 cert246Data.nilLevelT21 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift23 cert246Data.nilLevelPmask23 cert246Data.nilLevelWidth23 cert246Data.nilLevelMask23 cert246Data.nilLevelShift22 cert246Data.nilLevelPmask22 cert246Data.nilLevelWidth22 cert246Data.nilLevelMask22 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 23 cert246Data.nilLevelT23 cert246Data.nilLevelT22 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift24 cert246Data.nilLevelPmask24 cert246Data.nilLevelWidth24 cert246Data.nilLevelMask24 cert246Data.nilLevelShift23 cert246Data.nilLevelPmask23 cert246Data.nilLevelWidth23 cert246Data.nilLevelMask23 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 24 cert246Data.nilLevelT24 cert246Data.nilLevelT23 t (t + 1) (t * (t + 1) / 2) = true := by sorry
