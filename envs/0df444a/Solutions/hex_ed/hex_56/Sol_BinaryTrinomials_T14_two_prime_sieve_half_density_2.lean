-- Prove2me | solution 2 for BinaryTrinomials.T14_two_prime_sieve_half_density
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:13:54.109571+00:00
-- url     : https://prove2.me/submissions/d2aeb1e2-c340-40a0-a97a-bb1d1f4011c7

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    (List.filter (fun r => r % 3 == 1 || r % 6 == 5) [0, 1, 2, 3, 4, 5]).length = 3 := by
  decide
