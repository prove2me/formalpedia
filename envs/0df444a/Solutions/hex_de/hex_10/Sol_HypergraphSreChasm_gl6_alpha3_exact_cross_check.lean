-- Prove2me | solution 1 for HypergraphSreChasm.gl6_alpha3_exact_cross_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:51:46.424499+00:00
-- url     : https://prove2.me/submissions/b593bb9d-c9ee-436e-8065-c984942a51a2

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 * 16384 + 1395 * 2944 + 54684 * 1024 + 357120 * 529 + 166656 * 319 + 468720 * 424 : Nat)
      * 4194304 = 2 ^ 20 * 16384 * 122299 := by
  decide
