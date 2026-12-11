-- Prove2me | solution 1 for LrsStructureRecovery.T16_lrs_c06_gf3_6_k4_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:13:51.974843+00:00
-- url     : https://prove2.me/submissions/1753696e-9493-4e76-bf11-8f315305fc6a

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    2 * 4 + 2 * (2 - 2 + 1) = 10 ∧ 3 * 4 - 10 = 2 := by decide
