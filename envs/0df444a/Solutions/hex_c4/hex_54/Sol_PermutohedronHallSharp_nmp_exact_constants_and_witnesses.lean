-- Prove2me | solution 1 for PermutohedronHallSharp.nmp_exact_constants_and_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:33:10.221945+00:00
-- url     : https://prove2.me/submissions/68535611-2a25-4c6a-bcdb-e999da94052a

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution :
    (9 ^ 10 > 3 * 8 ^ 10) ∧
    (124 * 4094 < 519156) ∧
    (123446568960 * 3483638676 < 399072960 * 1085570781624) := by
  decide
