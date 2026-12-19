-- Prove2me | Theorems.hex_03.hex_f2.Thm_cert246Data_moment_base_values
-- name    : cert246Data.moment_base_values
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:15:44.890476+00:00
-- url     : https://prove2.me/theorems/03f2af7e-3cb9-5662-9a79-998df2f9bb89
-- title:
--   Initial moment values for every pair of packed signatures
-- statement:
--   For $0\leq s\leq t<272$, the initial moment table entry at the triangular index of $(s,t)$ equals one if both signature fields are zero and equals zero otherwise.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/TableSound.lean and Sums.lean. Specialized to the hosted base row checks.

import Definitions.hex_f2.hex_e0.Def_PG246_FirstLevelsData
open cert246Data

theorem cert246Data.moment_base_values (s t : ℕ) (ht : t < 272) (hs : s ≤ t) :
    treeAt nilLevelShift0 nilLevelPmask0 nilLevelWidth0 nilLevelMask0 nilLevelT0 (triIdx s t) =
      if sigField sigEnc s = 0 ∧ sigField sigEnc t = 0 then 1 else 0 := by sorry
