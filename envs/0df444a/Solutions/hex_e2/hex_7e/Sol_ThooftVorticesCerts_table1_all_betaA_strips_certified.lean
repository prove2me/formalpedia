-- Prove2me | solution 1 for ThooftVorticesCerts.table1_all_betaA_strips_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:41:49.442732+00:00
-- url     : https://prove2.me/submissions/184f2d05-ec84-4ca1-be63-0648f0836239

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (table1Rows.length == 8 && checkAllList checkStripRow table1Rows) = true := by decide +kernel
