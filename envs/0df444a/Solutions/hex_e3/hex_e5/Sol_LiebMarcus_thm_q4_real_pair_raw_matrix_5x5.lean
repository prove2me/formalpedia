-- Prove2me | solution 1 for LiebMarcus.thm_q4_real_pair_raw_matrix_5x5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:45:53.743901+00:00
-- url     : https://prove2.me/submissions/38a5d24d-2290-4676-8112-b744d9694266

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    let H : List (List Int) :=
      [ [ 25,  10, -10,  10, -10],
        [ 10,  25,  17,   4,  -4],
        [-10,  17,  25,  -4,   4],
        [ 10,   4,  -4,  25,  17],
        [-10,  -4,   4,  17,  25] ]
    let C : List (List Int) :=
      [ [ 25,  17,   4,  -4],
        [ 17,  25,  -4,   4],
        [  4,  -4,  25,  17],
        [ -4,   4,  17,  25] ]
    let delta := permInt H - 25 * permInt C
    delta = 3436800 ∧ 3436800 * 625 = 537 * 4000000 ∧ 537 < 625 := by
  decide
