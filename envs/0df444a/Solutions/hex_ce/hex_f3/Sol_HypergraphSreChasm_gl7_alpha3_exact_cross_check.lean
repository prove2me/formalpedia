-- Prove2me | solution 1 for HypergraphSreChasm.gl7_alpha3_exact_cross_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:52:31.196516+00:00
-- url     : https://prove2.me/submissions/888fb09b-4598-4f97-8b53-681023e733ac

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 * 524288 + 11811 * 94208 + 2314956 * 32768 + 45354240 * 16928
      + 59527440 * 13568 + 21165312 * 10208 + 1763776 * 20288 + 2222357760 * 8768
      + 17778862080 * 6128 + 238109760 * 6848 + 444471552 * 4928
      + 13545799680 * 5168 : Nat) * 134217728 = 2 ^ 35 * 524288 * 1521143 := by
  decide
