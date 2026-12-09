-- Prove2me | solution 2 for DistanceKemeny.cert_kemeny_constants_and_small_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:12:08.057581+00:00
-- url     : https://prove2.me/submissions/0883a074-dab5-49d5-8a01-36dde1e4bcf1

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution :
    (1 : Int) * 16 < 3 * 6 ∧
    (3 : Int) * 6 - 1 * 16 = 2 ∧
    (3 : Int) * 4 < 1 * 16 ∧
    (720000 : Int) < 849 * 849 ∧
    (27 : Int) * 2 < 3 * 20 ∧
    (7 : Int) * 2 < 5 * 3 ∧
    (23 : Int) * 2 < 7 * 7 ∧
    (77 : Int) * 2 < 9 * 18 ∧
    (557 : Int) * 2 < 9 * 130 := by
  decide
