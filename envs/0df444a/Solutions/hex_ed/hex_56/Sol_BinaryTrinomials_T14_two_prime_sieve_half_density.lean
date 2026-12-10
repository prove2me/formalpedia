-- Prove2me | solution 1 for BinaryTrinomials.T14_two_prime_sieve_half_density
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:45:00.134305+00:00
-- url     : https://prove2.me/submissions/9d8871b6-27b6-46eb-ab1b-40b4b5051397

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution :
    (List.filter (fun r => r % 3 == 1 || r % 6 == 5) [0, 1, 2, 3, 4, 5]).length = 3 := by
  decide
