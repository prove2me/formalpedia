-- Prove2me | solution 1 for LrsStructureRecovery.T17_lrs_c09_saturation_barrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:13:35.139243+00:00
-- url     : https://prove2.me/submissions/5a18e300-2698-4211-940a-2eb1c5e8e07f

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    3 * 4 + 3 * (3 - 3 + 1) = 15 ∧ min 15 (4 * 4) = 15 := by decide
