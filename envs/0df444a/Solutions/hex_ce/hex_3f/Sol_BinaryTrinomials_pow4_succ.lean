-- Prove2me | solution 1 for BinaryTrinomials.pow4_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:12:31.399546+00:00
-- url     : https://prove2.me/submissions/03ec9c6d-026d-4fff-865b-68af0a3f9466

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 1) = 4 * pow4 k := rfl
