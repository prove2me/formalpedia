-- Prove2me | solution 2 for LrsStructureRecovery.T16_lrs_c06_gf3_6_k4_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:25:51.027206+00:00
-- url     : https://prove2.me/submissions/8dcc8a96-d953-4c30-ad27-7d1a1c606add

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    2 * 4 + 2 * (2 - 2 + 1) = 10 ∧ 3 * 4 - 10 = 2 :=
  ⟨rfl, rfl⟩
