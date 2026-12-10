-- Prove2me | solution 2 for ThooftVorticesCerts.table1_all_betaA_strips_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:41:54.296222+00:00
-- url     : https://prove2.me/submissions/0317b436-e47e-4a49-b727-720c8a45d48b

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (table1Rows.length == 8 && checkAllList checkStripRow table1Rows) = true := rfl
