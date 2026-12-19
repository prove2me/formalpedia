-- Prove2me | Theorems.hex_45.hex_b9.Thm_cert246Data_all_active_moment_steps
-- name    : cert246Data.all_active_moment_steps
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:22:08.86159+00:00
-- url     : https://prove2.me/theorems/45b941c2-fbe6-5024-a9f4-f6fe6315d005
-- title:
--   All 24 active moment transitions for the 272 signature rows
-- statement:
--   For every level $1\leq j\leq 24$ and every $0\leq s\leq t<272$ active at that level, the table value at the triangular index of $(s,t)$ equals the prescribed recurrence computed from the preceding level. Activity means that the combined signature count lies in $[j,2j]$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/LevelConcreteSound.lean and Kernel/Moments.lean. Direct assembly of hosted active row checks.

import Definitions.hex_0c.hex_18.Def_PG246_MomentLevels
open cert246Data

theorem cert246Data.all_active_moment_steps (level s t : ℕ) (hpos : 0 < level) (hl : level ≤ 24)
    (ht : t < 272) (hs : s ≤ t)
    (ha : nilActive level (sigCount (sigField sigEnc s) + sigCount (sigField sigEnc t)) = true) :
    nilLevelAt nilLevelShifts nilLevelPmasks nilLevelWidths nilLevelMasks nilLevelTrees
      level (triIdx s t) =
    nilLevelEntry sigEnc eraseEnc factT level nilLevelShifts nilLevelPmasks
      nilLevelWidths nilLevelMasks nilLevelTrees s t := by sorry
