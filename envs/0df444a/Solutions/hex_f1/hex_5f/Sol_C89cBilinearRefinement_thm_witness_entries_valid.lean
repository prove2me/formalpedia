-- Prove2me | solution 1 for C89cBilinearRefinement.thm_witness_entries_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:34:32.711062+00:00
-- url     : https://prove2.me/submissions/75017a58-ad21-41bb-ada0-f250b06b2fde

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    (2339 : Int) + 924 = 3263 ∧ (2339 : Int) - 924 = 1415 ∧
    (0 : Int) ≤ 1415 ∧ (1415 : Int) ≤ 3263 := by
  decide
