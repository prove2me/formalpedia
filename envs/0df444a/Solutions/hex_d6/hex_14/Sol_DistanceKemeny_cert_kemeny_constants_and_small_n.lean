-- Prove2me | solution 1 for DistanceKemeny.cert_kemeny_constants_and_small_n
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:46.541208+00:00
-- url     : https://prove2.me/submissions/05cdd756-2603-49d1-92d8-e3a4d672f9c7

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
#print axioms solution
