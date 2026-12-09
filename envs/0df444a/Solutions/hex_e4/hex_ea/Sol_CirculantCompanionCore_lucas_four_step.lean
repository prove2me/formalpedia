-- Prove2me | solution 1 for CirculantCompanionCore.lucas_four_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:39:24.931751+00:00
-- url     : https://prove2.me/submissions/6d78ef02-2227-4dab-8bf0-84db44d7bead

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas (n + 4) = 3 * lucas (n + 1) + 2 * lucas n := by
  simp only [lucas]
  omega
