-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm5_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:01:11.930961+00:00
-- url     : https://prove2.me/submissions/6f6a49e6-39f7-4cda-a1de-6955c70d0510

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution :
    (2 ^ 4 * 7 = 2 ^ 3 * 14) ∧
    (4 * 2 ^ (8 - 4 + 1) = 32 * 4) ∧
    (1 * 2 ^ (20 - 4 + 1) * (2 * 4 * 6) = 2 ^ 12 * 4 ^ 3 * 24) ∧
    (16 * (5 * (4 * 8 * 12 * 16) + 2 * (1536 + 768 + 512 + 384)) = 4 * 8 * 8 * 2320) ∧
    (1 + 3 = 4 ∧ 4 * 1 + 3 * 1 = 7) ∧
    (1 + 3 + 2 = 6) ∧
    (1 * 40 = 40) ∧
    (5 * 100 = 500) := by
  decide
