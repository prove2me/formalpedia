-- Prove2me | solution 2 for LrsStructureRecovery.T17_lrs_c09_saturation_barrier
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:26:02.464398+00:00
-- url     : https://prove2.me/submissions/64044498-5665-471f-a86c-c7bce2597314

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    3 * 4 + 3 * (3 - 3 + 1) = 15 ∧ min 15 (4 * 4) = 15 :=
  ⟨rfl, rfl⟩
