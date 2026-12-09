-- Prove2me | solution 1 for CirculantCompanionCore.even_reversal_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:38:06.327286+00:00
-- url     : https://prove2.me/submissions/e0ab0294-6c49-41ca-967e-cc3d64fd9914

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    1 + 1 + (m - 1) + (m - 1) = 2 * m := by
  omega
